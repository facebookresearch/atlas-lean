/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace WantedExt.Analysis.RegularSturmLiouvilleWanted

/-- **Regular Sturm–Liouville equation.** Let $a<b$ be real endpoints, let
$p,q,r : \mathbb{R} \to \mathbb{R}$ satisfy $p\in C^1[a,b]$ and
$q,r\in C[a,b]$, and suppose $p(x)>0$ and $r(x)>0$ for every $x\in[a,b]$.
For $z\in\mathbb{C}$, the regular Sturm–Liouville equation is the predicate
on states $(y,w)$, with $y,w : \mathbb{R}\to\mathbb{C}$, that holds exactly when
$y\in C^2[a,b]$, $w(x)=p(x)y'(x)$ for every $x\in[a,b]$, and
$$-(p y')'(x)+q(x)y(x)=z r(x)y(x),\qquad
y'(x)=w(x)/p(x),\qquad w'(x)=(q(x)-z r(x))y(x)$$
for every $a<x<b$. Derivatives are with respect to the real variable;
at the endpoints $y'$ is the derivative within $[a,b]$.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS, Graduate Studies in Mathematics 140, author-hosted version,
§5.3, (5.43)–(5.45), p. 153,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf. -/
public def_wanted regularSturmLiouvilleEquation
    (a b : ℝ) (_hab : a < b) (p q r : ℝ → ℝ)
    (_hp : ContDiffOn ℝ 1 p (Set.Icc a b))
    (_hq : ContinuousOn q (Set.Icc a b))
    (_hr : ContinuousOn r (Set.Icc a b))
    (_hp_pos : ∀ x ∈ Set.Icc a b, 0 < p x)
    (_hr_pos : ∀ x ∈ Set.Icc a b, 0 < r x) (z : ℂ) :
    { equation : (ℝ → ℂ) → (ℝ → ℂ) → Prop //
      ∀ y w, equation y w ↔
        ContDiffOn ℝ 2 y (Set.Icc a b) ∧
        (∀ x ∈ Set.Icc a b,
          w x = (p x : ℂ) * derivWithin y (Set.Icc a b) x) ∧
        (∀ x ∈ Set.Ioo a b,
          -deriv (fun t => (p t : ℂ) * derivWithin y (Set.Icc a b) t) x +
            (q x : ℂ) * y x = z * (r x : ℂ) * y x) ∧
        (∀ x ∈ Set.Ioo a b,
          HasDerivAt y (w x / (p x : ℂ)) x ∧
          HasDerivAt w (((q x : ℂ) - z * (r x : ℂ)) * y x) x) }

end WantedExt.Analysis.RegularSturmLiouvilleWanted
