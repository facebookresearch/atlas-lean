# Polar coordinates for additive Haar measure

Let $E$ be a finite-dimensional real normed space with its Borel σ-algebra, $d=\dim E$, and $\mu$ an additive Haar measure on $E$. Write $S=\{e\in E:\|e\|=1\}$. The angular measure $\sigma$ on $S$ assigns each Borel set $A\subseteq S$ the mass

$$
\sigma(A)=d\,\mu(\{re:e\in A,\ 0<r<1\}).
$$

On $(0,\infty)$ let $\nu$ have density $r^{\max(d-1,0)}$ with respect to Lebesgue measure. The map

$$
P:E\setminus\{0\}\longrightarrow S\times(0,\infty),\qquad
P(y)=\left(\frac{y}{\|y\|},\|y\|\right)
$$

is measurable and sends the measure induced by $\mu$ on the punctured space to $\sigma\otimes\nu$. In dimension zero both the domain and the target of $P$ are empty.

## Sources

- Mathlib, [the measure-preserving polar map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L143-L145 "MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd"), [angular measure on Borel sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L66-L67 "MeasureTheory.Measure.toSphere_apply'") and [radial measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L114-L115 "MeasureTheory.Measure.volumeIoiPow").
