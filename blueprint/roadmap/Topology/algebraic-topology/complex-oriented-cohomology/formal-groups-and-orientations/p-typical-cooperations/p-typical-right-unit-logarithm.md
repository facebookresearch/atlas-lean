# The logarithm formula for the target-law map

Fix a prime $p$, and let $\eta_R:V\to A=V[t_1,t_2,\ldots]$ classify the
target law of the universal strict matched pair. In $A\otimes\mathbb Q$,

$$\eta_R(\ell_n)=\sum_{i=0}^{n}\ell_i t_{n-i}^{p^i}\qquad(n\geq0),$$

where $\ell_0=t_0=1$, and the $\ell_i$ on the right come from $\eta_L$.
The rational formula describes the integral map defined by the
universal target law.

## Proof sketch

The strict isomorphism $f:F_L\to F_R$ gives
$\log_{F_R}(x)=\log_{F_L}(f^{-1}(x))$. Its inverse coordinate is
$\sum_i^{F_L}t_ix^{p^i}$. Applying the logarithm changes this to the
ordinary sum

$$\sum_{i,j\geq0}\ell_i t_j^{p^i}x^{p^{i+j}}.$$

Comparison of the coefficient of $x^{p^n}$ gives the formula. This
calculation occurs only after rationalization. Integrality of $\eta_R$
comes from the universal pair, and $A\hookrightarrow A\otimes\mathbb Q$
is injective because $A$ is a polynomial ring over the torsion-free $V$.

## Depends on

- [The split p-typical Lazard coefficient map](../p-typical-formal-groups/p-typical-lazard-retract.md)
- [Universal p-typical logarithm coefficients](../p-typical-formal-groups/p-typical-logarithm-coefficients.md)
- [The universal strict matched-pair coefficient ring](universal-p-typical-strict-matched-pair.md)

## Proof depends on

- [Formal groups over Q-algebras have a unique logarithm](../formal-group-logarithm-rational.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Theorem A2.1.27(d) and its complete logarithm proof, pp. 350–351.
