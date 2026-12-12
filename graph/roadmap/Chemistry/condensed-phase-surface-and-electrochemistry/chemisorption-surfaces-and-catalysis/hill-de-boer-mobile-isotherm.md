# Hill–de Boer Mobile Adsorption Isotherm and Critical Point

For a mobile adsorbed layer obeying the two-dimensional van der Waals equation, the isotherm is $Kp=\frac{\theta}{1-\theta}\exp\big(\frac{\theta}{1-\theta}-\frac{2a\theta}{bk_BT}\big)$, strictly increasing exactly when $k_BT\ge8a/(27b)$, with critical coverage $\theta_c=1/3$.

Let the adsorbed layer have spreading pressure $\Phi$ and area per molecule $\sigma>b$, obeying

$$
\Big(\Phi+\frac{a}{\sigma^2}\Big)(\sigma-b)=k_BT,
$$

with excluded area $b>0$, attraction constant $a>0$ and coverage $\theta=b/\sigma\in(0,1)$. Assume the gas is ideal at pressure $p>0$ and the Gibbs adsorption equation $d\Phi=k_BT\,\sigma^{-1}\,d\ln p$ holds at constant temperature. Then:

**(i) Isotherm.** There is a constant $K>0$, fixed by the Henry-law limit $Kp\sim\theta$ as $\theta\to0^+$, such that

$$
Kp=\frac{\theta}{1-\theta}\exp\Big(\frac{\theta}{1-\theta}-\frac{2a\theta}{bk_BT}\Big).
$$

**(ii) Monotonicity.** $p(\theta)$ is strictly increasing on $(0,1)$ if and only if $k_BT\ge k_BT_c:=8a/(27b)$; for $T<T_c$ it decreases on a nonempty open interval (a two-dimensional phase transition).

**(iii) Critical point.** At $T=T_c$ the unique inflection with $p'=0$ is at $\theta_c=1/3$, i.e. $\sigma_c=3b$, with critical spreading pressure $\Phi_c=a/(27b^2)$.

## Context

The Hill–de Boer isotherm is the mobile counterpart of the Fowler–Guggenheim lattice isotherm and describes two-dimensional gas–liquid condensation of physisorbed and weakly chemisorbed layers. Its critical constants mirror those of the three-dimensional van der Waals fluid.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $\Phi=\frac{k_BT}{b}\frac{\theta}{1-\theta}-\frac{a}{b^2}\theta^2$, the Gibbs equation gives $\frac{d\ln p}{d\theta}=\frac{b}{k_BT\theta}\frac{d\Phi}{d\theta}=\frac{1}{\theta(1-\theta)^2}-\frac{2a}{bk_BT}$. Integrating with $\int\frac{d\theta}{\theta(1-\theta)^2}=\ln\frac{\theta}{1-\theta}+\frac{\theta}{1-\theta}+\mathrm{const}$ gives (i), with the constant fixed by the Henry limit. Since $\theta(1-\theta)^2$ has maximum $4/27$ on $(0,1)$, attained only at $\theta=1/3$, the derivative is nonnegative everywhere, vanishing at most at one point, exactly when $2a/(bk_BT)\le27/4$, which yields (ii) and (iii); $\Phi_c$ follows by substitution. The prerequisites are the Gibbs adsorption isotherm for an ideal gas phase, the integration above, and elementary one-variable optimization.

## Sources

- [T. L. Hill, Statistical mechanics of multimolecular adsorption. II. Localized and mobile adsorption and absorption, J. Chem. Phys. 14 (1946) 441–453](https://doi.org/10.1063/1.1724166)
