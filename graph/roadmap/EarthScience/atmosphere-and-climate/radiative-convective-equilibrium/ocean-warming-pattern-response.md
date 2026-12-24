# Green’s-function flux response to an ocean warming pattern

In a single atmospheric model with prescribed sea temperatures, fix a control state, the sea ice cover and the external forcing. Index the ocean cells free of ice by a finite nonempty set $I$. Give cell $i$ area $a_i>0$ and set $A=\sum_{i\in I}a_i$. Write $x_i$ for the change in sea surface temperature there. For $x\in\mathbb R^I$ let $\langle x\rangle=A^{-1}\sum_{i\in I}a_i x_i$.

Let $N$ be the net downward radiative flux across the outer boundary of the atmosphere, averaged globally. At time scales of a month or more, assume the change in $N$ depends instantaneously and linearly on $x$. Write $L:\mathbb R^I\to\mathbb R$ for this linear response map. For the unit perturbation $e_i$ of cell $i$ alone, write

$$
G_i=\frac{A}{a_i}L(e_i)
$$

for the area-normalised local sensitivity. Then for every pattern $x$ with $\sum_{i\in I}a_i x_i\ne 0$, the flux response per unit change in mean ocean temperature is

$$
\frac{L(x)}{\langle x\rangle}
=\frac{\sum_{i\in I}G_i a_i x_i}{\sum_{i\in I}a_i x_i}.
$$

## Depends on

None.

## Proof depends on

- Expansion of a vector into its individual cell contributions (`LinearMap.sum_single_apply` in Mathlib).

## Sources

- The Mathlib Community, *Mathlib*, [`LinearMap.sum_single_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Pi.lean#L118-L119), `Mathlib/LinearAlgebra/Pi.lean`, lines 118–119 at the linked revision (coordinate expansion only).
- J. Bloch-Johnson et al., [*The Green’s Function Model Intercomparison Project (GFMIP) Protocol*](https://centaur.reading.ac.uk/115194/), J. Adv. Model. Earth Syst. 16 (2024), e2023MS003700, §1, p. 2 (flux sign), §2, pp. 3–5 (response assumptions and controls), (2) on p. 5 and the unnumbered identity immediately following it on p. 6; §2.1, p. 8 (global flux). Here their scalar observable is $N$, and $L(e_i)$ represents the partial derivative in (2) under linearity. The mean in the denominator excludes land and ice, unlike the global temperature used for the feedback parameter $\lambda$ on p. 2. This identity does not assert that the estimates in (3) and (5) are exact.
