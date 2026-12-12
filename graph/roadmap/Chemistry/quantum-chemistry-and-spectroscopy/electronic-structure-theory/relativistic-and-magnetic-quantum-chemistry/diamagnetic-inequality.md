# Diamagnetic Inequality

For any locally square-integrable vector potential $A$ and any $f$ in the magnetic Sobolev space, $|f|$ lies in $H^1$ and the gradient of $|f|$ is pointwise dominated by the covariant derivative of $f$; hence magnetic fields can only raise kinetic energy.

Let $n\ge 1$ and $A\in L^2_{\mathrm{loc}}(\mathbb{R}^n;\mathbb{R}^n)$. The magnetic Sobolev space is

$$
H^1_A(\mathbb{R}^n)=\big\{f\in L^2(\mathbb{R}^n;\mathbb{C}):\ (\nabla+iA)f\in L^2(\mathbb{R}^n;\mathbb{C}^n)\big\},
$$

where $(\nabla+iA)f$ is understood in the sense of distributions; it is well defined because $Af\in L^1_{\mathrm{loc}}$ by the Cauchy-Schwarz inequality.

**Theorem.** If $f\in H^1_A(\mathbb{R}^n)$, then $|f|\in H^1(\mathbb{R}^n)$ and

$$
\big|\nabla|f|(x)\big|\le\big|(\nabla+iA)f(x)\big|\qquad\text{for almost every }x\in\mathbb{R}^n .
$$

Consequently

$$
\int_{\mathbb{R}^n}\big|\nabla|f|\big|^2\,dx\le\int_{\mathbb{R}^n}\big|(\nabla+iA)f\big|^2\,dx .
$$

The same holds with $\nabla-iA$ in place of $\nabla+iA$, by replacing $A$ with $-A$.

## Context

The diamagnetic inequality is the basic tool for transferring nonmagnetic bounds (Sobolev, Lieb-Thirring, Hardy) to electrons in magnetic fields. It expresses the diamagnetism of spinless charged particles and is used throughout the stability theory of atoms and molecules in magnetic fields.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $f\in L^1_{\mathrm{loc}}$ and $\nabla f=(\nabla+iA)f-iAf\in L^1_{\mathrm{loc}}$, $f\in W^{1,1}_{\mathrm{loc}}$, and the chain rule for $W^{1,1}_{\mathrm{loc}}$ functions gives $\nabla|f|=\operatorname{Re}\big(\overline{\operatorname{sgn}f}\,\nabla f\big)$ almost everywhere, where $\operatorname{sgn}f=f/|f|$ on $\{f\ne 0\}$ and $0$ elsewhere. Because $A$ is real, $\operatorname{Re}\big(\overline{\operatorname{sgn}f}\,iAf\big)=0$, so $\nabla|f|=\operatorname{Re}\big(\overline{\operatorname{sgn}f}\,(\nabla+iA)f\big)$, and the pointwise bound follows from $|\operatorname{sgn}f|\le 1$. Square integrability of the right side then gives $|f|\in H^1$. Prerequisites are the chain rule for $|f|$ with $f\in W^{1,1}_{\mathrm{loc}}$ (via the regularization $\sqrt{|f|^2+\varepsilon^2}$), the fact that $\nabla|f|=0$ almost everywhere on $\{f=0\}$, and distributional products of $L^2_{\mathrm{loc}}$ and $L^2$ functions.

## Sources

- [E. H. Lieb and M. Loss, Analysis, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001), Thm. 7.21](https://doi.org/10.1090/gsm/014)
