/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private def probe (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => (1-p)*probe p n f+p*probe p n (fun j => f (j+1))

private theorem linearProbe (p a b : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    probe p n (fun i => a*f i+b*g i)=a*probe p n f+b*probe p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [probe,ih]; ring

private theorem composeProbe (p t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    probe p n (fun j => probe t j f)=probe (p*t) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [probe]; rw [ih,linearProbe,ih,ih]; ring

private theorem orderProbe (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) (f g : ℕ → ℝ)
    (le : ∀ i ≤ n, f i ≤ g i) : probe p n f≤probe p n g ∧
      (probe p n f=probe p n g ↔ ∀ i≤n,f i=g i) := by
  induction n generalizing f g with
  | zero => simpa [probe] using le 0 le_rfl
  | succ n ih =>
    have l := ih f g (fun i h => le i (by omega))
    have r := ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i h => le (i+1) (by omega))
    have a := sub_pos.mpr hp.2; have b := hp.1
    simp only [probe]; refine ⟨add_le_add (mul_le_mul_of_nonneg_left l.1 a.le)
      (mul_le_mul_of_nonneg_left r.1 b.le),?_⟩; constructor
    · intro eq; have ll : probe p n f=probe p n g := by
        apply le_antisymm l.1; by_contra! low
        nlinarith only [eq,mul_nonneg b.le (sub_nonneg.mpr r.1),mul_pos a (sub_pos.mpr low)]
      have rr : probe p n (fun i => f (i+1))=probe p n (fun i => g (i+1)) := by
        rw [ll] at eq; exact (mul_left_cancel₀ b.ne' (add_left_cancel eq))
      intro i hi; cases i with
      | zero => exact l.2.mp ll 0 (Nat.zero_le _)
      | succ i => exact r.2.mp rr i (by omega)
    · intro h; rw [l.2.mpr (fun i le => h _ (by omega)),r.2.mpr (fun i le => h _ (by omega))]

private theorem diagonalProbe (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (m : ℕ) (f g : ℕ → ℝ) :
    (∀ n<m,probe p n f=probe p n g) ↔ ∀ n<m,f n=g n := by
  constructor
  · intro all n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro nm; by_contra diff
      have fail (f g : ℕ → ℝ) (prev : ∀ i<n,f i=g i) (fg : f n<g n) : probe p n f<probe p n g := by
        have le i (h : i≤n) : f i≤g i := by
          rcases h.eq_or_lt with rfl|lt
          · exact fg.le
          · exact (prev i lt).le
        have r := orderProbe p hp n f g le
        exact lt_of_le_of_ne r.1 (fun e => fg.ne (r.2.mp e _ le_rfl))
      have prev i (h : i<n) := ih i h (by omega)
      rcases lt_or_gt_of_ne diff with l|r
      · exact (fail _ _ prev l).ne (all n nm)
      · exact (fail _ _ (fun i h => (prev i h).symm) r).ne (all n nm).symm
  · intro h n nm; exact (orderProbe p hp n f g (fun i hi => (h i (by omega)).le)).2.mpr
      (fun i hi => h i (by omega))

-- Pricing reading (not formalized here): a sale starts with one to $M$ units, $n$
-- independent prefix customers each buy with probability $p$, and the order of one high
-- and one low terminal offer is then swapped. The expected revenue difference is a common
-- positive gain times the probability that exactly one unit remains, and $f_j$ is that
-- gain times the probability of starting with $j + 1$ units, so `R p f n` is the reading
-- at depth $n$. The proof thins the weights by $p/q$ and then cuts them off at the cap; it
-- uses the cap on both sequences for the final identification.
/-- **Any one late reading resolves a capped calibration.** For real $p$ and
$f : \mathbb{N} \to \mathbb{R}$, let $R_p f(n)$ be the value at $0$ of the $n$-fold iterate
of the map $g \mapsto (i \mapsto (1 - p)g(i) + p\,g(i + 1))$ applied to $f$; equivalently
$R_p f(n) = \sum_{k=0}^{n}\binom{n}{k}p^k(1 - p)^{n-k}f(k)$. Fix $M \in \mathbb{N}$, and
call $f$ admissible if $f \ge 0$, $f(i) = 0$ for all $i \ge M$, and $f(j) > 0$ for some
$j < M$.
- For $0 < p < q < 1$ and admissible $f$, there is an admissible $g$ with
  $R_q g(n) = R_p f(n)$ for all $n < M$ and $R_q g(n) < R_p f(n)$ for every $n \ge M$.
  Every real sequence $v$ with $v(i) = 0$ for all $i \ge M$ and $R_q v(n) = R_p f(n)$ for
  all $n < M$ equals $g$.
- For $p, q \in (0, 1)$ and admissible $f$ and $g$, if $R_p f(n) = R_q g(n)$ for all
  $n < M$ and for one $h \ge M$, then $p = q$ and $f = g$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent prefix purchase decisions.
The capped rival, its strict gap at every later depth and the identification are derived
here. -/
theorem late_stock_swap_calibration (M : ℕ) :
    let R := fun (p : ℝ) (f : ℕ → ℝ) (n : ℕ) =>
      ((fun (g : ℕ → ℝ) i => (1-p)*g i+p*g (i+1))^[n]) f 0
    let ok := fun f : ℕ → ℝ => (∀ i, 0 ≤ f i) ∧ (∀ i, M ≤ i → f i = 0) ∧ ∃ j < M, 0 < f j
    (∀ p ∈ Ioo (0 : ℝ) 1,∀ f,ok f → ∀ q∈Ioo (0:ℝ) 1,p < q →
      ∃ g,ok g ∧ (∀ n < M, R q g n=R p f n) ∧ (∀ n,M ≤ n → R q g n < R p f n) ∧
        ∀ v,(∀ i, M ≤ i → v i = 0) → (∀ n < M, R q v n=R p f n) → v=g) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1,∀ q∈Ioo (0:ℝ) 1,∀ f g,ok f → ok g → (∀ n < M, R p f n=R q g n) →
        ∀ h,M≤h → R p f h=R q g h → p=q ∧ f=g := by
  intro R ok
  have rep p f n : R p f n=probe p n f := by
    let step := fun (g : ℕ → ℝ) i => (1-p)*g i+p*g (i+1)
    have val j i : (step^[j]) f i=probe p j (fun k => f (i+k)) := by
      induction j generalizing i with
      | zero => simp [probe]
      | succ j ih =>
        rw [Function.iterate_succ_apply']; change (1-p)*((step^[j]) f i)+p*((step^[j]) f (i+1))=_
        rw [ih,ih,probe]; simp only [Nat.add_right_comm i 1 _,Nat.add_assoc]
    simpa [R,step] using val n 0
  have z p n : probe p n (fun _ => 0)=0 := by
    induction n with | zero => rfl | succ n ih => simp [probe,ih]
  have calibrate p (hp : p ∈ Ioo (0 : ℝ) 1) f (valid : ok f) q (hq : q∈Ioo (0:ℝ) 1) (pq : p<q) :
      ∃ g,ok g ∧ (∀ n < M, R q g n=R p f n) ∧ (∀ n,M ≤ n → R q g n < R p f n) ∧
        ∀ v,(∀ i, M ≤ i → v i = 0) → (∀ n < M, R q v n=R p f n) → v=g := by
    let t := p/q; have pt : t∈Ioo (0:ℝ) 1 := ⟨div_pos hp.1 hq.1,(div_lt_one hq.1).mpr pq⟩
    let w := fun n => probe t n f; let g := fun n => if n<M then w n else 0
    obtain ⟨j,jm,pj⟩ := valid.2.2
    have nn n : 0≤w n := by rw [←z t n]; exact (orderProbe t pt n _ _ (fun i _ => valid.1 i)).1
    have pos n (jn : j≤n) : 0<w n := by
      apply lt_of_le_of_ne (nn _); intro bad
      have h : probe t n (fun _ => 0)=w n := (z ..).trans bad
      exact pj.ne ((orderProbe t pt n _ _ (fun i _ => valid.1 i)).2.mp h j jn)
    have fit n : R q w n=R p f n := by
      simp only [rep,w,composeProbe]; dsimp only [t]; rw [mul_div_cancel₀ _ hq.1.ne']
    have le i : g i≤w i := by
      dsimp only [g]; split <;> first | rfl | exact nn _
    have localFit n (h : n<M) : R q g n=R p f n := by
      rw [←fit,rep,rep]; exact (orderProbe q hq n g w (fun i _ => le i)).2.mpr
        (fun i hi => by simp [g,show i<M by omega])
    refine ⟨g,⟨fun i => by dsimp only [g]; split <;> first | exact nn _ | rfl,
      fun i hi => by simp [g,not_lt.mpr hi],j,jm,by simpa [g,jm] using pos j le_rfl⟩,localFit,?_,?_⟩
    · intro n mn; rw [←fit,rep,rep]; have h := orderProbe q hq n g w (fun i _ => le i)
      refine lt_of_le_of_ne h.1 (fun e => ?_)
      have atM := h.2.mp e M mn
      have gM : g M=0 := by simp [g]
      rw [gM] at atM; exact (pos M jm.le).ne atM
    · intro v legal data; have eq n (hn : n<M) : probe q n v=probe q n g := by
        rw [←rep,←rep,data n hn,localFit n hn]
      have same := (diagonalProbe q hq M v g).mp eq; funext i; by_cases h : i<M
      · exact same i h
      · rw [legal _ (by omega)]; simp [g,h]
  refine ⟨calibrate,?_⟩; intro p hp q hq f g valid legal early h mh late
  have order (p q : ℝ) (hp : p∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
      (f g : ℕ → ℝ) (valid : ok f) (legal : ok g) (lt : p<q)
      (eq : ∀ n < M, R p f n=R q g n) : R q g h < R p f h := by
    obtain ⟨v,_,_,strict,uniq⟩ := calibrate p hp f valid q hq lt
    rw [uniq g legal.2.1 (fun n hn => (eq n hn).symm)]; exact strict h mh
  have pq : p=q := le_antisymm (le_of_not_gt (fun gt => (order q p hq hp g f legal valid gt
    (fun n hn => (early n hn).symm)).ne late)) (le_of_not_gt (fun gt =>
      (order p q hp hq f g valid legal gt early).ne late.symm))
  subst q; refine ⟨rfl,?_⟩; simp_rw [rep] at early; have same := (diagonalProbe p hp M f g).mp early
  funext i; by_cases bound : i<M
  · exact same _ bound
  · rw [valid.2.1 _ (by omega),legal.2.1 _ (by omega)]

end MathlibExt.Probability
