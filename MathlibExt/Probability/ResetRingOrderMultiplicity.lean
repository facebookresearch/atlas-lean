/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Two simultaneous restart-inflow limits on a hidden ring

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies probability transport on regular
walks. Counting insertion histories of hidden cyclic orders with two restart-inflow limits
is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ResetRingOrderMultiplicity
open Finset

/-- **Predecessor in a circular directory constructed by insertion.**
Start with label zero. At insertion $i$, put the new label $i+1$ immediately before
the chosen existing label $h_i≤i$. Swap their two predecessor entries. Positions
beyond the constructed directory are left fixed. The choices $h_0,\dots,h_{n-1}$ form the
insertion history; results below count insertion histories.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan uses regular walks on labeled vertices.
This insertion representation of a cyclic directory is local. -/
noncomputable def predecessor : ℕ → (ℕ → ℕ) → Equiv.Perm ℕ
  | 0, _ => Equiv.refl _
  | n+1, h => (Equiv.swap (n+1) (h n)).trans (predecessor n h)

private theorem outside (n) (h : ℕ → ℕ) (ok : ∀ i < n, h i ≤ i) (x) (top : n < x) :
    predecessor n h x=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have off : x ≠ h n := by have hh := ok n (by omega); omega
    dsimp only [predecessor,Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) off]
    exact ih (fun i hi ↦ ok i (by omega)) (by omega)

private theorem within (n) (h : ℕ → ℕ) (ok : ∀ i < n, h i ≤ i) {x} (hx : x ≤ n) :
    predecessor n h x≤n := by
  by_contra! high; have fix := outside n h ok _ high
  have eq := (predecessor n h).injective fix; omega

private theorem valid (n : ℕ) (h : ℕ → ℕ) (ok : ∀ i < n, h i ≤ i) (w : ℕ → ℝ) (mono : Monotone w)
    (non : ∀ i, 0 ≤ w i) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∀ j≤n,p*w (predecessor n h j)≤w j) ↔ ∀ i < n, p*w (i+1)≤w (h i) := by
  induction n with
  | zero => simp [predecessor,mul_le_of_le_one_left (non 0) hp.2]
  | succ n ih =>
    have small := fun i (hi : i < n) ↦ ok i (by omega)
    have s := ok n (by omega); have move := outside n h small (n+1) (by omega)
    have chosen : predecessor (n+1) h (h n)=n+1 := by simp [predecessor,move]
    have last : predecessor (n+1) h (n+1)=predecessor n h (h n) := by simp [predecessor]
    have keep (j : ℕ) (hj : j≤n) (diff : j≠h n) : predecessor (n+1) h j=predecessor n h j := by
      simp [predecessor,Equiv.swap_apply_of_ne_of_ne (by omega : j≠n+1) diff]
    constructor
    · intro good; have ch := good (h n) (by omega); rw [chosen] at ch
      have prev : ∀ j≤n,p*w (predecessor n h j)≤w j := by
        intro j hj; by_cases same : j=h n
        · subst j; exact (mul_le_mul_of_nonneg_left (mono (show predecessor n h (h n)≤n+1 from
            (within n h small s).trans (by omega))) hp.1).trans ch
        · simpa only [keep j hj same] using good j (by omega)
      intro i hi; rcases Nat.lt_or_eq_of_le (show i≤n by omega) with e|e
      · exact (ih small).1 prev i e
      · simpa [e] using ch
    · intro choice; have prev := (ih small).2 (fun i hi ↦ choice i (by omega))
      intro j hj; by_cases islast : j=n+1
      · rw [islast,last]; exact (prev (h n) s).trans (mono (by omega))
      · by_cases same : j=h n
        · rw [same,chosen]; exact choice n (by omega)
        · exact (keep j (by omega) same) ▸ prev j (by omega)

private theorem missed (n k j : ℕ) (h : ℕ → ℕ) (ok : ∀ i < n, h i ≤ i)
    (jk : j ≤ k) (kn : k ≤ n) : predecessor n h j ≤ k ↔ ∀ i, k ≤ i → i < n → h i ≠ j := by
  induction n with
  | zero => constructor <;> intro _ <;> first | (intro i _ hi; omega) | exact jk
  | succ n ih =>
    by_cases small : n<k
    · have ek : k=n+1 := by omega
      constructor
      · intro _ i _ _; omega
      · intro _; rw [ek]; exact within _ h ok (by omega)
    · have kn' : k≤n := by omega
      have prev := ih (fun i hi ↦ ok i (by omega)) kn'
      by_cases chosen : h n=j
      · have e : predecessor (n+1) h j=n+1 := by
          change predecessor n h (Equiv.swap (n+1) (h n) j)=n+1
          rw [chosen,Equiv.swap_apply_right]
          exact outside n h (fun i hi ↦ ok i (by omega)) _ (by omega)
        rw [e]; constructor
        · omega
        · intro bad; exact False.elim (bad n kn' (by omega) chosen)
      · have e : predecessor (n+1) h j=predecessor n h j := by
          simp [predecessor,Equiv.swap_apply_of_ne_of_ne (by omega : j≠n+1) (Ne.symm chosen)]
        rw [e,prev]; constructor
        · intro q i lo hi; by_cases a : i=n
          · simpa [a] using chosen
          · exact q i lo (by omega)
        · intro q i lo hi; exact q i lo (by omega)

/-- **Count insertion histories whose ring limits restarting into two named light sites.**
Site masses $w_i$ are nonnegative, sum to one on labels zero through $n$, and are strictly
increasing with the label. A tick advances in a hidden circular order with chance $p$ in
$(0,1)$; otherwise it draws from a common restart law $r$. Choose two different light
sites $x<y≤k$ and leave at least two heavier sites. In addition to stationarity, require
the actual restart inflow at both named sites $j$ to be strictly below $w_j-pw_k$.
For a set $Z$ of names, let $M(Z)$ multiply the numbers of eligible insertion slots:
step $i$ can choose any label $j≤i$ with $pw_{i+1}≤w_j$, except that stages $i≥k$ cannot
choose names in $Z$. The number of insertion histories whose ring admits such a law with
both strict inflow bounds is $M(∅)-M(\{x\})-M(\{y\})+M(\{x,y\})$. This counts insertion
histories, not independent single-site fits; different histories may use different restart
laws. The same law is used on all departures.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies probability transport in regular
walks. The simultaneous restart-inflow count over insertion histories is proved here. -/
theorem multiplicity (n k x y : ℕ) (xy : x < y) (yk : y ≤ k) (room : k + 2 ≤ n) (w : ℕ → ℝ)
    (inc : StrictMono w) (non : ∀ i, 0 ≤ w i) (norm : (∑ j ∈ range (n + 1), w j) = 1)
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    let ext := fun (c : (i : Fin n) → Fin (i.val+1)) (a : ℕ) ↦ if ha : a < n then (c
        ⟨a,ha⟩).val else 0
    let stationary := fun c (r : ℕ → ℝ) ↦ (∀ j≤n,0≤r j) ∧ (∑ j∈range (n+1),r j)=1 ∧
      ∀ j≤n,w j=p*w (predecessor n (ext c) j)+(1-p)*r j
    let menu := fun (Z : Finset ℕ) ↦ ∏ i : Fin n, ((univ : Finset (Fin (i.val+1))).filter
      (fun (j : Fin (i.val+1)) ↦ p*w (i.val+1)≤w j.val ∧ (k ≤ i.val → j.val∉Z))).card
    Nat.card {c // ∃ r, stationary c r ∧ (1-p)*r x<w x-p*w k ∧ (1-p)*r y<w y-p*w k} +
      menu {x} + menu {y} = menu ∅ + menu {x,y} := by
  classical
  intro ext stationary menu
  let feasible := fun c ↦ ∃ r, stationary c r
  let admiss := fun (c : (i : Fin n) → Fin (i.val+1)) ↦ ∀ i,p*w (i.val+1)≤w (c i).val
  have iff (c) : feasible c ↔ admiss c := by
    let h := ext c; let P := predecessor n h; let S := range (n+1)
    have hc (k) (hk : k<n) : h k=(c ⟨k,hk⟩).val := by simp [h,ext,hk]
    have ok (k) (hk : k<n) : h k≤k := (hc k hk) ▸ Nat.le_of_lt_succ (c ⟨k,hk⟩).isLt
    have inside {j} (hj : j∈S) : P j∈S := mem_range.mpr (Nat.lt_succ_of_le (within n h ok
        (Nat.le_of_lt_succ (mem_range.mp hj))))
    have mapped : S.map P.toEmbedding=S := eq_of_subset_of_card_le
      (fun j m ↦ by obtain ⟨x,xs,rfl⟩ := mem_map.mp m; exact inside xs) (by simp)
    have mass : (∑ j∈S,w (P j))=1 := by
      calc
        _ = ∑ j∈S.map P.toEmbedding,w j := (Finset.sum_map S P.toEmbedding w).symm
        _ = _ := by rw [mapped]; exact norm
    have test := valid n h ok w inc.monotone non p ⟨hp.1.le,hp.2.le⟩
    constructor
    · rintro ⟨r,rp,_,stat⟩; intro i; rw [←hc i i.isLt]
      apply test.1 _ i i.isLt; intro j hj
      have z := stat j hj; linarith only [z,mul_nonneg (sub_nonneg.mpr hp.2.le) (rp j hj)]
    · intro prob
      have entry := test.2 (fun k hk ↦ by rw [hc k hk]; exact prob ⟨k,hk⟩)
      let r := fun j ↦ (w j-p*w (P j))/(1-p)
      refine ⟨r,fun j hj ↦ div_nonneg (sub_nonneg.mpr (entry j hj)) (sub_nonneg.mpr hp.2.le),?_,?_⟩
      · change ∑ j∈S,(w j-p*w (P j))/(1-p)=1
        rw [←sum_div,sum_sub_distrib,←mul_sum,mass]; change (_-p*1)/(1-p)=1
        rw [norm,mul_one,div_self (by linarith only [hp.2])]
      · intro j _
        change w j=p*w (P j)+(1-p)*((w j-p*w (P j))/(1-p))
        field_simp [(sub_pos.mpr hp.2).ne']
        ring
  let miss := fun (c : (i : Fin n) → Fin (i.val+1)) j ↦ ∀ i : Fin n,k ≤ i.val → (c i).val≠j
  have small (c) (j : ℕ) (jk : j≤k) : predecessor n (ext c) j≤k ↔ miss c j := by
    have ed (i : ℕ) (hi : i < n) : ext c i=(c ⟨i,hi⟩).val := by simp [ext,hi]
    have ok (i : ℕ) (hi : i < n) : ext c i ≤ i := by
      rw [ed i hi]; exact Nat.le_of_lt_succ (c ⟨i,hi⟩).isLt
    rw [missed n k j (ext c) ok jk (by omega)]
    exact ⟨fun q i ki ↦ (ed i i.isLt) ▸ q i ki i.isLt,
      fun q i ki hi ↦ by rw [ed i hi]; exact q ⟨i,hi⟩ ki⟩
  let V := univ.filter admiss
  have card (Z : Finset ℕ) : (V.filter (fun c ↦ ∀ j∈Z,miss c j)).card=menu Z := by
    let test := fun (i : Fin n) (j : Fin (i.val+1)) ↦ p*w (i.val+1)≤w j.val ∧ (k ≤ i.val → j.val∉Z)
    let e : {c // c∈V.filter (fun c ↦ ∀ j∈Z,miss c j)} ≃ ((i : Fin n) → {j // test i j}) :=
      { toFun := fun c i ↦ ⟨c.val i,(mem_filter.mp (mem_filter.mp c.property).1).2 i,
          fun ki m ↦ (mem_filter.mp c.property).2 _ m i ki rfl⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).val,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          fun i ↦ (f i).property.1⟩,fun j m i ki eq ↦ (f i).property.2 ki (eq.symm ▸ m)⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_pi]; apply prod_congr rfl
    intro i _; exact Fintype.card_subtype _
  have inflow (c r) (stat : stationary c r) (j) (jk : j≤k) :
      (1-p)*r j<w j-p*w k ↔ ¬miss c j := by
    have h := stat.2.2 j (by omega)
    rw [←small c j jk,not_le,←inc.lt_iff_lt]
    constructor
    · intro a; apply (mul_lt_mul_iff_right₀ hp.1).mp; linarith only [a,h]
    · intro a; have b := mul_lt_mul_of_pos_left a hp.1; linarith only [b,h]
  let good := fun c ↦ ∃ r, stationary c r ∧ (1-p)*r x<w x-p*w k ∧ (1-p)*r y<w y-p*w k
  have yes (c) : good c ↔ c∈V ∧ ¬miss c x ∧ ¬miss c y := by
    constructor
    · rintro ⟨r,h,hx,hy⟩; exact ⟨mem_filter.mpr ⟨mem_univ _,(iff c).1 ⟨r,h⟩⟩,
        (inflow c r h x (by omega)).1 hx,(inflow c r h y yk).1 hy⟩
    · rintro ⟨v,hx,hy⟩; obtain ⟨r,h⟩ := (iff c).2 (mem_filter.mp v).2
      exact ⟨r,h,(inflow c r h x (by omega)).2 hx,(inflow c r h y yk).2 hy⟩
  change Nat.card {c // good c}+_+_=_
  have g : Nat.card {c // good c}=(V.filter (fun c ↦ ¬miss c x ∧ ¬miss c y)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; congr 1; ext c; simp [yes]
  rw [g,←card,←card,←card,←card]
  simp only [card_filter,←sum_add_distrib]; apply sum_congr rfl; intro c _
  by_cases a : miss c x <;> by_cases b : miss c y <;> simp [a,b]

end MathlibExt.Probability.ResetRingOrderMultiplicity
