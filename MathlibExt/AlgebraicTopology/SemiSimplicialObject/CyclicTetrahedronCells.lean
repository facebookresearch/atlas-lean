/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! # The face pairs of a cyclic ring of tetrahedra -/

public noncomputable section

open Function CategoryTheory

namespace CyclicTetrahedra

local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 4
local notation "skip" j:arg => Fin.succAboveOrderEmb j
-- In sector i the vertices are bottom pole, top pole, and the two equatorial endpoints.
-- Restricting both identities along every ordered subface generates the labels in all degrees.
inductive Seam (n k : ℕ) : (ZMod n × (Emb k)) → (ZMod n × (Emb k)) → Prop
  | vertical (i : ZMod n) (e : Fin (k + 1) ↪o Fin 3) :
    Seam n k (i, e.trans (skip (2 : Fin 4))) (i + 1, e.trans (skip (3 : Fin 4)))
  | cap (i : ZMod n) (e : Fin (k + 1) ↪o Fin 3) :
    Seam n k (i, e.trans (skip (1 : Fin 4))) (i + 1, e.trans (skip (0 : Fin 4)))

abbrev Cell (n k : ℕ) :=
  Quot (Seam n k)

@[expose]
def label {n k : ℕ} (i : ZMod n) (e : Emb k) : Cell n k :=
  Quot.mk _ (i, e)

lemma vertical {n k : ℕ} (i : ZMod n) (e : Fin (k + 1) ↪o Fin 3) :
    label i (e.trans (skip (2 : Fin 4))) =
      label (i + 1) (e.trans (skip (3 : Fin 4))) :=
  Quot.sound (.vertical i e)

lemma cap {n k : ℕ} (i : ZMod n) (e : Fin (k + 1) ↪o Fin 3) :
    label i (e.trans (skip (1 : Fin 4))) =
      label (i + 1) (e.trans (skip (0 : Fin 4))) :=
  Quot.sound (.cap i e)

lemma representatives {n k : ℕ} (c : Cell n k) : ∃ i e, label i e = c := by
  obtain ⟨⟨i, e⟩, h⟩ := Quot.exists_rep c; exact ⟨i, e, h⟩

def restrict {n k l : ℕ} (g : Fin (k + 1) ↪o Fin (l + 1)) (c : Cell n l) :
    Cell n k :=
  Quot.lift (fun p : ZMod n × (Emb l) ↦ label p.1 (g.trans p.2))
    (fun x y h ↦ by
      cases h with
      | vertical i e => exact vertical i (g.trans e)
      | cap i e => exact cap i (g.trans e))
    c

lemma restrict_label {n k l : ℕ} (g : Fin (k + 1) ↪o Fin (l + 1)) (i : ZMod n)
    (e : Emb l) : restrict g (label i e) = label i (g.trans e) := by
  unfold restrict label; rfl

@[expose]
def diagram (n : ℕ) : SemiSimplicialObject (Type) where
  obj a := Cell n a.unop.len
  map f := ↾(restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id a := by
    apply ConcreteCategory.hom_ext; intro c
    obtain ⟨i, e, rfl⟩ := representatives c; change restrict _ (label i e) = _
    rw [restrict_label]; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro c
    obtain ⟨i, e, rfl⟩ := representatives c
    change
      restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) (label i e) =
        restrict _ (restrict _ (label i e))
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp, restrict_label, restrict_label,
      restrict_label]
    rfl

-- Distinguish the pole and rim positions. On a mixed pair also retain its cyclic offset,
-- which is unchanged under either face pairing.
private def bit (a : Fin 4) : Bool :=
  decide (2 ≤ a.val)

private def gap {n : ℕ} (i : ZMod n) (a b : Fin 4) : ZMod n :=
  if a.val < 2 ∧ 2 ≤ b.val then i + (b.val : ZMod n) - 2 - (a.val : ZMod n) else 0

private def codes {n k : ℕ} (i : ZMod n) (e : Emb k) :
    (Fin (k + 1) → Bool) × (Fin (k + 1) → Fin (k + 1) → ZMod n) :=
  (fun a ↦ bit (e a), fun a b ↦ gap i (e a) (e b))

private lemma vbit (a : Fin 3) :
    bit ((skip (2 : Fin 4)) a) = bit ((skip (3 : Fin 4)) a) := by fin_cases a <;> rfl

private lemma vgap {n : ℕ} (s : ZMod n) (a b : Fin 3) :
    gap s ((skip (2 : Fin 4)) a) ((skip (2 : Fin 4)) b) =
      gap (s + 1) ((skip (3 : Fin 4)) a) ((skip (3 : Fin 4)) b) := by
  fin_cases a <;> fin_cases b <;>
      norm_num [gap, Fin.succAboveOrderEmb_apply, Fin.succAbove] <;>
    ring

private lemma cbit (a : Fin 3) :
    bit ((skip (1 : Fin 4)) a) = bit ((skip (0 : Fin 4)) a) := by fin_cases a <;> rfl

private lemma cgap {n : ℕ} (s : ZMod n) (a b : Fin 3) :
    gap s ((skip (1 : Fin 4)) a) ((skip (1 : Fin 4)) b) =
      gap (s + 1) ((skip (0 : Fin 4)) a) ((skip (0 : Fin 4)) b) := by
  fin_cases a <;> fin_cases b <;>
      norm_num [gap, Fin.succAboveOrderEmb_apply, Fin.succAbove];
    ring

private lemma seamCode {n k : ℕ} {p q : ZMod n × (Emb k)} (h : Seam n k p q) :
    codes p.1 p.2 = codes q.1 q.2 := by
  cases h with
  | vertical i e =>
    exact
      Prod.ext (funext (fun a ↦ vbit (e a)))
        (funext (fun a ↦ funext (fun b ↦ vgap i (e a) (e b))))
  | cap i e =>
    exact
      Prod.ext (funext (fun a ↦ cbit (e a)))
        (funext (fun a ↦ funext (fun b ↦ cgap i (e a) (e b))))

private def code {n k : ℕ} :
    Cell n k → (Fin (k + 1) → Bool) × (Fin (k + 1) → Fin (k + 1) → ZMod n) :=
  Quot.lift (fun p ↦ codes p.1 p.2) (fun _ _ h ↦ seamCode h)

def kind {n k : ℕ} (c : Cell n k) : Fin (k + 1) → Bool :=
  (code c).1

def offset {n k : ℕ} (c : Cell n k) (a b : Fin (k + 1)) : ZMod n :=
  (code c).2 a b

private def vr {k : ℕ} (i : Fin (k + 1)) : Fin 1 ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) (by intro a b h; omega)

private def er {k : ℕ} (i j : Fin (k + 1)) (h : i < j) : Fin 2 ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono ![i, j]
    (by
      intro x y hy
      fin_cases x <;> fin_cases y <;>
        first
        | exact h
        | exact False.elim (by simp_all))

variable {n : ℕ}

def pole (n : ℕ) : Cell n 0 :=
  label 0 (vr 0)

def rim (n : ℕ) : Cell n 0 :=
  label 0 (vr 2)

def axis (n : ℕ) : Cell n 1 :=
  label 0 (er 0 1 (by decide))

def equator (n : ℕ) : Cell n 1 :=
  label 0 (er 2 3 (by decide))

def spoke (i : ZMod n) : Cell n 1 :=
  label i (er 0 2 (by decide))

def bottom (i : ZMod n) : Cell n 2 :=
  label i (skip (1 : Fin 4))

def wall (i : ZMod n) : Cell n 2 :=
  label i (skip (3 : Fin 4))

def sector (i : ZMod n) : Cell n 3 :=
  label i (.refl _)

private lemma periodic {Y : Type} [NeZero n] (f : ZMod n → Y)
    (h : ∀ i, f (i + 1) = f i) (i : ZMod n) : f i = f 0 := by
  have eq (k : ℕ) : f (k : ZMod n) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h, ih]
  simpa using eq i.val

private lemma vA [NeZero n] (i : ZMod n) : label i (vr 0) = pole n :=
  periodic (fun j ↦ label j (vr 0)) (fun j ↦ (vertical j (vr 0)).symm) i

private lemma vB [NeZero n] (i : ZMod n) : label i (vr 2) = rim n :=
  periodic (fun j ↦ label j (vr 2)) (fun j ↦ (cap j (vr 1)).symm) i

private lemma vA' [NeZero n] (i : ZMod n) : label i (vr 1) = pole n := by
  have h : label (i - 1) (vr 0) = label (i - 1 + 1) (vr 1) := cap (i - 1) (vr 0)
  rw [sub_add_cancel] at h; exact h.symm.trans (vA _)

private lemma vB' [NeZero n] (i : ZMod n) : label i (vr 3) = rim n :=
  (vertical i (vr 2)).trans (vB (i + 1))

private lemma ee {k : ℕ} {e f : Emb k} (h : ∀ i, e i = f i) : e = f :=
  RelEmbedding.ext h

private lemma er_eq {n : ℕ} (e f : Fin 2 ↪o Fin (n + 1)) (a : e 0 = f 0)
    (b : e 1 = f 1) : e = f :=
  RelEmbedding.ext (by intro i; fin_cases i <;> assumption)

private lemma v_edge (i : ZMod n) (a b : Fin 3) (h : a < b) :
    label i
        (er ((skip (2 : Fin 4)) a) ((skip (2 : Fin 4)) b)
          ((skip (2 : Fin 4)).strictMono h)) =
      label (i + 1)
        (er ((skip (3 : Fin 4)) a) ((skip (3 : Fin 4)) b)
          ((skip (3 : Fin 4)).strictMono h)) := by
  have eq := vertical i (er a b h)
  convert eq using 1 <;> apply congrArg (label _) <;> apply er_eq <;> rfl

private lemma c_edge (i : ZMod n) (a b : Fin 3) (h : a < b) :
    label i
        (er ((skip (1 : Fin 4)) a) ((skip (1 : Fin 4)) b)
          ((skip (1 : Fin 4)).strictMono h)) =
      label (i + 1)
        (er ((skip (0 : Fin 4)) a) ((skip (0 : Fin 4)) b)
          ((skip (0 : Fin 4)).strictMono h)) := by
  have eq := cap i (er a b h)
  convert eq using 1 <;> apply congrArg (label _) <;> apply er_eq <;> rfl

private lemma axis_at [NeZero n] (i : ZMod n) :
    label i (er 0 1 (by decide)) = axis n :=
  periodic (fun j ↦ label j (er 0 1 (by decide)))
    (fun j ↦ (v_edge j 0 1 (by decide)).symm) i

private lemma eq_at [NeZero n] (i : ZMod n) :
    label i (er 2 3 (by decide)) = equator n :=
  periodic (fun j ↦ label j (er 2 3 (by decide)))
    (fun j ↦ (c_edge j 1 2 (by decide)).symm) i

private lemma e03 (i : ZMod n) : label i (er 0 3 (by decide)) = spoke (i + 1) :=
  v_edge i 0 2 (by decide)

private lemma e12 (i : ZMod n) : label i (er 1 2 (by decide)) = spoke (i - 1) := by
  have e : spoke (i - 1) = label (i - 1 + 1) (er 1 2 (by decide)) :=
    c_edge (i - 1) 0 1 (by decide)
  rw [sub_add_cancel] at e; exact e.symm

private lemma e13 (i : ZMod n) : label i (er 1 3 (by decide)) = spoke i := by
  have e : label i (er 1 3 (by decide)) = label (i + 1) (er 1 2 (by decide)) :=
    v_edge i 1 2 (by decide)
  rw [e, e12, add_sub_cancel_right]

private lemma f0 (i : ZMod n) : label i (skip (0 : Fin 4)) = bottom (i - 1) := by
  have e : bottom (i - 1) = label (i - 1 + 1) (skip (0 : Fin 4)) :=
    cap (i - 1) (.refl _)
  rw [sub_add_cancel] at e; exact e.symm

private lemma f2 (i : ZMod n) : label i (skip (2 : Fin 4)) = wall (i + 1) :=
  vertical i (.refl _)

private lemma enumEdges :
    ∀ f : Fin 2 → Fin 4,
      f 0 < f 1 →
        f = ![0, 1] ∨
          f = ![0, 2] ∨ f = ![0, 3] ∨ f = ![1, 2] ∨ f = ![1, 3] ∨ f = ![2, 3] :=
  by decide

private lemma enumFaces :
    ∀ f : Fin 3 → Fin 4, f 0 < f 1 → f 1 < f 2 → ∃ i : Fin 4, f = i.succAbove := by
  decide

private lemma enumTop (e : Emb 3) : e = .refl _ := by
  have a := e.strictMono (show (0 : Fin 4) < 1 by decide)
  have b := e.strictMono (show (1 : Fin 4) < 2 by decide)
  have c := e.strictMono (show (2 : Fin 4) < 3 by decide)
  have ub : (e 3).val < 4 := (e 3).isLt; apply RelEmbedding.ext; intro i
  fin_cases i <;> apply Fin.ext
  · change (e 0).val = 0; omega
  · change (e 1).val = 1; omega
  · change (e 2).val = 2; omega
  · change (e 3).val = 3; omega

lemma vertices [NeZero n] (x : Cell n 0) : x = pole n ∨ x = rim n := by
  obtain ⟨i, e, rfl⟩ := representatives x
  have eq : e = vr (e 0) := RelEmbedding.ext (fun j ↦ by fin_cases j; rfl); rw [eq]
  generalize e 0 = j; fin_cases j
  · exact .inl (vA i)
  · exact .inl (vA' i)
  · exact .inr (vB i)
  · exact .inr (vB' i)

lemma edges [NeZero n] (x : Cell n 1) :
    x = axis n ∨ x = equator n ∨ ∃ i, x = spoke i := by
  obtain ⟨i, e, rfl⟩ := representatives x
  rcases enumEdges e (e.strictMono (by decide)) with h | h | h | h | h | h
  · exact
      .inl
        ((congrArg (label i) (ee (f := er 0 1 (by decide)) (congrFun h))).trans
          (axis_at i))
  · exact
      .inr (.inr ⟨i, congrArg (label i) (ee (f := er 0 2 (by decide)) (congrFun h))⟩)
  · exact
      .inr
        (.inr
          ⟨i + 1,
            (congrArg (label i) (ee (f := er 0 3 (by decide)) (congrFun h))).trans
              (e03 i)⟩)
  · exact
      .inr
        (.inr
          ⟨i - 1,
            (congrArg (label i) (ee (f := er 1 2 (by decide)) (congrFun h))).trans
              (e12 i)⟩)
  · exact
      .inr
        (.inr
          ⟨i,
            (congrArg (label i) (ee (f := er 1 3 (by decide)) (congrFun h))).trans
              (e13 i)⟩)
  · exact
      .inr
        (.inl
          ((congrArg (label i) (ee (f := er 2 3 (by decide)) (congrFun h))).trans
            (eq_at i)))

lemma faces (x : Cell n 2) : (∃ i, x = bottom i) ∨ ∃ i, x = wall i := by
  obtain ⟨i, e, rfl⟩ := representatives x
  obtain ⟨j, h⟩ := enumFaces e (e.strictMono (by decide)) (e.strictMono (by decide))
  have eq : e = skip j := RelEmbedding.ext (congrFun h); rw [eq]; fin_cases j
  · exact .inl ⟨_, f0 _⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, f2 _⟩
  · exact .inr ⟨_, rfl⟩

lemma sectors (x : Cell n 3) : ∃ i, x = sector i := by
  obtain ⟨i, e, rfl⟩ := representatives x; rw [enumTop e]; exact ⟨i, rfl⟩

instance high (n k : ℕ) : IsEmpty (Cell n (k + 4)) :=
  ⟨fun c ↦ by
    obtain ⟨i, e, _⟩ := representatives c
    have h := Fintype.card_le_of_injective e e.injective; simp at h⟩

lemma offset_spoke (i : ZMod n) : offset (spoke i) 0 1 = i := by
  change i + ((2 : ℕ) : ZMod n) - 2 - ((0 : ℕ) : ZMod n) = i; norm_num

lemma offset_bottom (i : ZMod n) : offset (bottom i) 0 1 = i := by
  change i + ((2 : ℕ) : ZMod n) - 2 - ((0 : ℕ) : ZMod n) = i; norm_num

lemma offset_wall (i : ZMod n) : offset (wall i) 0 2 = i := by
  change i + ((2 : ℕ) : ZMod n) - 2 - ((0 : ℕ) : ZMod n) = i; norm_num

lemma offset_sector (i : ZMod n) : offset (sector i) 0 2 = i := by
  change i + ((2 : ℕ) : ZMod n) - 2 - ((0 : ℕ) : ZMod n) = i; norm_num

lemma vertices_ne (n : ℕ) : pole n ≠ rim n := fun h ↦
  Bool.false_ne_true (congrArg (fun c : Cell n 0 ↦ kind c 0) h)

lemma edge_types (i : ZMod n) :
    axis n ≠ equator n ∧ axis n ≠ spoke i ∧ equator n ≠ spoke i :=
  ⟨fun h ↦ Bool.false_ne_true (congrArg (fun c : Cell n 1 ↦ kind c 0) h), fun h ↦
    Bool.false_ne_true (congrArg (fun c : Cell n 1 ↦ kind c 1) h), fun h ↦
    (Ne.symm Bool.false_ne_true) (congrArg (fun c : Cell n 1 ↦ kind c 0) h)⟩

lemma face_types (i j : ZMod n) : bottom i ≠ wall j := fun h ↦
  (Ne.symm Bool.false_ne_true) (congrArg (fun c : Cell n 2 ↦ kind c 1) h)

lemma spoke_inj : Injective (@spoke n) := fun i j h ↦
  (offset_spoke i).symm.trans
    ((congrArg (fun c ↦ offset c 0 1) h).trans (offset_spoke j))

lemma bottom_inj : Injective (@bottom n) := fun i j h ↦
  (offset_bottom i).symm.trans
    ((congrArg (fun c ↦ offset c 0 1) h).trans (offset_bottom j))

lemma wall_inj : Injective (@wall n) := fun i j h ↦
  (offset_wall i).symm.trans
    ((congrArg (fun c ↦ offset c 0 2) h).trans (offset_wall j))

lemma sector_inj : Injective (@sector n) := fun i j h ↦
  (offset_sector i).symm.trans
    ((congrArg (fun c ↦ offset c 0 2) h).trans (offset_sector j))

/-- **The four faces of a sector come from three successive sector indices.**

For any natural number $n$ (for $n=0$ the indices are integers), take tetrahedra $T_i$
indexed by $i\in\mathbb Z/n$, each with its vertices ordered $0,1,2,3$ (bottom pole, top pole,
$v_i$, $v_{i+1}$). Glue face $013$ of $T_i$ to face $012$ of $T_{i+1}$, and face $023$ of $T_i$ to
face $123$ of $T_{i+1}$, both preserving the vertex order.
The cells of each dimension are the ordered subfaces of the $T_i$ modulo the equivalence
relation generated by these two identifications and their restrictions to ordered subfaces.
Write $D_i$ and $F_i$ for the faces $023$ and $012$ of $T_i$. For $j=0,1,2,3$, the face of
$T_i$ obtained by deleting vertex $j$ is $D_{i-1}$, $D_i$, $F_{i+1}$ and $F_i$, respectively.
The list retains repeated faces.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma sector_faces (i : ZMod n) (j : Fin 4) :
    restrict (skip j) (sector i) =
      ![bottom (i - 1), bottom i, wall (i + 1), wall i] j := by
  unfold sector; rw [restrict_label]; fin_cases j
  · exact f0 i
  · rfl
  · exact f2 i
  · rfl

private lemma cut (i : ZMod n) (j : Fin 4) (k : Fin 3) :
    restrict (skip k) (label i (skip j)) =
      label i
        (er (j.succAbove (k.succAbove 0)) (j.succAbove (k.succAbove 1))
          ((skip j).strictMono ((skip k).strictMono (by decide)))) :=
  by rw [restrict_label]; apply congrArg (label i); exact er_eq _ _ rfl rfl

lemma bottom_sides [NeZero n] (i : ZMod n) (j : Fin 3) :
    restrict (skip j) (bottom i) = ![equator n, spoke (i + 1), spoke i] j := by
  unfold bottom; rw [cut]; fin_cases j
  · exact eq_at i
  · exact e03 i
  · rfl

lemma wall_sides [NeZero n] (i : ZMod n) (j : Fin 3) :
    restrict (skip j) (wall i) = ![spoke (i - 1), spoke i, axis n] j := by
  unfold wall; rw [cut]; fin_cases j
  · exact e12 i
  · rfl
  · exact axis_at i

private lemma tip (i : ZMod n) (a b : Fin 4) (h : a < b) (j : Fin 2) :
    restrict (skip j) (label i (er a b h)) =
      label i (vr ((er a b h) (j.succAbove 0))) := by
  rw [restrict_label]; apply congrArg (label i); apply RelEmbedding.ext; intro l
  fin_cases l; rfl

lemma axis_ends [NeZero n] (j : Fin 2) : restrict (skip j) (axis n) = pole n := by
  unfold axis; rw [tip]; fin_cases j
  · exact vA' 0
  · rfl

lemma equator_ends [NeZero n] (j : Fin 2) : restrict (skip j) (equator n) = rim n := by
  unfold equator; rw [tip]; fin_cases j
  · exact vB' 0
  · rfl

lemma spoke_ends [NeZero n] (i : ZMod n) (j : Fin 2) :
    restrict (skip j) (spoke i) = ![rim n, pole n] j := by
  unfold spoke; rw [tip]
  fin_cases j
  · exact vB i
  · exact vA i

private def Ecode (n : ℕ) : Bool ⊕ ZMod n → Cell n 1
  | .inl false => axis n
  | .inl true => equator n
  | .inr i => spoke i

private def Eeq (n : ℕ) [NeZero n] : (Bool ⊕ ZMod n) ≃ Cell n 1 :=
  Equiv.ofBijective (Ecode n)
    ⟨by
      rintro (b | i) (c | j) h
      · cases b <;> cases c <;>
          first
          | rfl
          | exact ((edge_types (0 : ZMod n)).1 h).elim
          | exact ((edge_types (0 : ZMod n)).1 h.symm).elim
      · cases b
        · exact ((edge_types j).2.1 h).elim
        · exact ((edge_types j).2.2 h).elim
      · cases c
        · exact ((edge_types i).2.1 h.symm).elim
        · exact ((edge_types i).2.2 h.symm).elim
      · exact congrArg Sum.inr (spoke_inj h), by
      intro c
      rcases edges c with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨.inl false, rfl⟩
      · exact ⟨.inl true, rfl⟩
      · exact ⟨.inr i, rfl⟩⟩

private def Feq (n : ℕ) : (ZMod n ⊕ ZMod n) ≃ Cell n 2 :=
  Equiv.ofBijective (Sum.elim bottom wall)
    ⟨by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (bottom_inj h)
      · exact (face_types _ _ h).elim
      · exact (face_types _ _ h.symm).elim
      · exact congrArg Sum.inr (wall_inj h), by
      intro x
      rcases faces x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩⟩

/-- **A cyclic ring of tetrahedra has two vertices and two faces per sector.**

For $n>0$, take tetrahedra $T_i$ indexed by $i\in\mathbb Z/n$, each with its vertices ordered
$0,1,2,3$ (bottom pole, top pole, $v_i$, $v_{i+1}$). Glue face $013$ of $T_i$ to face $012$ of
$T_{i+1}$, and face $023$ of $T_i$ to face $123$ of $T_{i+1}$, both preserving the vertex order.
The cells of each dimension are the ordered subfaces of the $T_i$ modulo the equivalence
relation generated by these two identifications and their restrictions to ordered subfaces.
The resulting numbers of vertices, edges, triangles and tetrahedra are $2$, $n+2$, $2n$ and $n$,
respectively. This count includes $n=1$ and $n=2$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 8, printed p. 131. -/
lemma counts (n : ℕ) [NeZero n] :
    Nat.card (Cell n 0) = 2 ∧
      Nat.card (Cell n 1) = n + 2 ∧
        Nat.card (Cell n 2) = 2 * n ∧ Nat.card (Cell n 3) = n := by
  have h : (Set.univ : Set (Cell n 0)) = {pole n, rim n} := by
    ext x
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact vertices x
  have top :=
    Equiv.ofBijective (@sector n)
      ⟨sector_inj, fun c ↦ by obtain ⟨i, e⟩ := sectors c; exact ⟨i, e.symm⟩⟩
  rw [← Set.ncard_univ (Cell n 0), h, Set.ncard_pair (vertices_ne n), ←
    Nat.card_congr (Eeq n), ← Nat.card_congr (Feq n), ← Nat.card_congr top]
  simp [Nat.card_eq_fintype_card, two_mul, Nat.add_comm]

end CyclicTetrahedra
