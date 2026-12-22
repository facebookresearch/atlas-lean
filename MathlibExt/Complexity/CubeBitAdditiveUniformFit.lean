/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset

/-- **Paired section gaps give the sharp weighted uniform error of a one-bit additive fit.**
The sites $x,y$ range over $\{0,1\}^n$ for some $n\ge0$ (a single site when $n=0$). Fit two
real tables $u,v$ on the sites by $g$ and $g+d$, with a real table $g$ and a single real offset
$d$. Sitewise absolute tolerances are $t a_x$ and $t b_x$, with positive weights and $t\ge0$.
Put $h_x=v_x-u_x$ and $s_x=a_x+b_x$. The minimum feasible $t$ is the largest
$(h_x-h_y)/(s_x+s_y)$ over ordered pairs of sites. At each tolerance $t\ge0$ the offsets $d$
that admit a fit are those in the intersection of $[h_x-ts_x,h_x+ts_x]$ over sites, and for any
$g,d$ a fit is equivalent to every $g_x$ lying in $[u_x-ta_x,u_x+ta_x]\cap[v_x-d-tb_x,v_x-d+tb_x]$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.8, p. 236, asks for an orthogonal coordinate decomposition in
squared norm. The different problem of weighted uniform additive approximation across a binary
coordinate, including the sharp paired-site error and all optimal section-offset intervals, is
proved here. -/
theorem cube_bit_additive_uniform_fit {n : ℕ} (u v a b : BoolCube n → ℝ)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) :
    let h := fun x => v x-u x
    let s := fun x => a x+b x
    let fits := fun (g : BoolCube n → ℝ) d t => ∀ x,|g x-u x|≤t*a x ∧ |g x+d-v x|≤t*b x
    let need := fun (e : BoolCube n × BoolCube n) => (h e.1-h e.2)/(s e.1+s e.2)
    ∃ e : BoolCube n × BoolCube n, IsGreatest (Set.range need) (need e) ∧
      IsLeast {t : ℝ | 0≤t ∧ ∃ g d,fits g d t} (need e) ∧ ∀ t : ℝ,0≤t →
        (∀ d,(∃ g,fits g d t) ↔ ∀ x,|d-h x|≤t*s x) ∧
        ∀ g d,fits g d t ↔ ∀ x,g x∈Set.Icc (max (u x-t*a x) (v x-d-t*b x))
          (min (u x+t*a x) (v x-d+t*b x)) := by
  classical
  intro h s fits need
  have ps x : 0<s x := add_pos (pa x) (pb x)
  have solve t (ht : 0≤t) : ∀ d,(∃ g,fits g d t) ↔ ∀ x,|d-h x|≤t*s x := by
    intro d; constructor
    · rintro ⟨g,ok⟩ x; have A := abs_le.mp (ok x).1; have B := abs_le.mp (ok x).2
      dsimp only [h,s]; apply abs_le.mpr; constructor <;> linarith only [A.1,A.2,B.1,B.2]
    · intro ok; refine ⟨fun x => max (u x-t*a x) (v x-d-t*b x),?_⟩; intro x
      have e := abs_le.mp (ok x); dsimp only [h,s] at e
      have A := mul_nonneg ht (pa x).le; have B := mul_nonneg ht (pb x).le
      dsimp only; constructor <;> apply abs_le.mpr <;> constructor <;>
        rcases le_total (u x-t*a x) (v x-d-t*b x) with le|le <;>
        (first | rw [max_eq_right le] | rw [max_eq_left le]) <;>
        linarith only [le,A,B,e.1,e.2]
  have data t (ht : 0≤t) : (∃ g d,fits g d t) ↔ ∀ x y,h x-h y≤t*(s x+s y) := by
    constructor
    · rintro ⟨g,d,ok⟩ x y; have v := (solve t ht d).mp ⟨g,ok⟩
      linarith only [(abs_le.mp (v x)).1,(abs_le.mp (v y)).2]
    · intro pairs; obtain ⟨x,_,mx⟩ := exists_max_image univ (fun y => h y-t*s y) univ_nonempty
      let d := h x-t*s x; obtain ⟨g,ok⟩ := (solve t ht d).mpr (fun y => by
        apply abs_le.mpr; dsimp only [d]; constructor <;>
          linarith only [mx y (mem_univ _),pairs x y])
      exact ⟨g,d,ok⟩
  obtain ⟨e,_,maxe⟩ := exists_max_image univ need univ_nonempty
  have le x y : need (x,y)≤need e := maxe _ (mem_univ _)
  let z : BoolCube n := fun _ => true
  have tpos : 0≤need e := by simpa [need] using le z z
  have feasible := (data _ tpos).mpr fun x y => (div_le_iff₀ (add_pos (ps x) (ps y))).mp (le x y)
  refine ⟨e,⟨⟨e,rfl⟩,fun t ⟨e',eq⟩ => eq ▸ maxe e' (mem_univ _)⟩,⟨⟨tpos,feasible⟩,?_⟩,?_⟩
  · rintro t ⟨nn,hyp⟩; exact (div_le_iff₀ (add_pos (ps _) (ps _))).mpr ((data t nn).mp hyp e.1 e.2)
  · intro t ht; refine ⟨solve t ht,?_⟩; intro g d; dsimp only [fits]; apply forall_congr'; intro x
    simp only [Set.mem_Icc,max_le_iff,le_min_iff,abs_le]
    constructor <;> intro h <;> rcases h with ⟨⟨a,b⟩,c,d⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end BooleanCube
