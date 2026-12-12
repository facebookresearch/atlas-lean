# Carathéodory's adiabatic inaccessibility theorem for the existence of entropy

If arbitrarily close to every state there are states that cannot be reached along adiabatic paths, then the nowhere-vanishing heat form is locally integrable: near each state it equals a nonvanishing integrating factor times the differential of an entropy function.

Let $n\ge2$, let $\Sigma\subseteq\mathbb{R}^n$ be open and connected, and let $\omega=\sum_{i=1}^n a_i(x)\,dx^i$ be a smooth $1$-form on $\Sigma$ with $\omega(x)\ne0$ for every $x\in\Sigma$ (the heat form of a simple thermodynamic system in coordinates $x$). A piecewise $C^1$ curve $\gamma:[0,1]\to\Sigma$ is *adiabatic* if $\omega_{\gamma(s)}(\dot\gamma(s))=0$ at every $s$ where $\gamma$ is differentiable. For an open set $U\subseteq\Sigma$ and $x\in U$, let $\mathcal{A}_U(x)$ be the set of endpoints $\gamma(1)$ of adiabatic curves with $\gamma(0)=x$ and $\gamma([0,1])\subseteq U$.

*Carathéodory's principle.* For every $x\in\Sigma$ and every open neighborhood $U\subseteq\Sigma$ of $x$, the set $\mathcal{A}_U(x)$ is not a neighborhood of $x$; that is, $U$ contains points arbitrarily close to $x$ that are adiabatically inaccessible from $x$ within $U$.

*Theorem.* Under Carathéodory's principle, $\omega\wedge d\omega=0$ on $\Sigma$, and every $x_0\in\Sigma$ has a connected open neighborhood $V$ with smooth functions $T,S:V\to\mathbb{R}$ such that

$$\omega=T\,dS\quad\text{on }V,\qquad T>0\text{ on }V,\qquad dS\ne0\text{ on }V.$$

The sign normalization $T>0$ is possible because a continuous nowhere-zero function on a connected set has constant sign, and replacing $(T,S)$ by $(-T,-S)$ flips it. Conversely, if $\omega=T\,dS$ near $x_0$, adiabatic curves stay in level sets of $S$, so the principle holds near $x_0$. For $n=2$ every nonvanishing $1$-form satisfies $\omega\wedge d\omega=0$, and the content of the theorem is in dimension $n\ge3$.

## Context

Graduate thermodynamics and differential geometry. Carathéodory's axiomatization derives the existence of entropy as a state function from an accessibility principle instead of heat engines. The conclusion is local; global integrating factors and the identification of $T$ with an absolute temperature need further hypotheses (for example on composite systems in thermal contact).

## Depends on

None.

## Proof depends on

None.

## Expansion

Suppose $(\omega\wedge d\omega)(p)\ne0$ at some $p\in\Sigma$. This is an open condition, so it holds on a neighborhood $W$ of $p$, and there the corank-one distribution $\mathcal{D}=\ker\omega$ is not involutive: for local frame fields $X,Y$ of $\mathcal{D}$ with $d\omega(X,Y)\ne0$ one has $\omega([X,Y])=-d\omega(X,Y)\ne0$, so $\mathcal{D}+[\mathcal{D},\mathcal{D}]=T\Sigma$ on $W$. By the Chow–Rashevskii theorem (local form, bracket-generating of step two), every point sufficiently close to $p$ is reachable from $p$ by a horizontal piecewise $C^1$ curve inside any prescribed neighborhood, contradicting the principle at $p$. Hence $\omega\wedge d\omega\equiv0$, and the Frobenius theorem for a nonvanishing $1$-form gives local $f,g$ with $\omega=f\,dg$ and $f\ne0$; on a connected neighborhood fix the sign to get $T>0$. Missing prerequisites: horizontal curves of distributions, the local Chow–Rashevskii accessibility theorem for step-two distributions, and the Frobenius integrability theorem for $1$-forms ($\omega\wedge d\omega=0$ iff locally $\omega=f\,dg$).

## Sources

- C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische Annalen 67 (1909), no. 3, 355–386, doi:10.1007/bf01450409.
- E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96, doi:10.1016/s0370-1573(98)00082-9 (discussion of Carathéodory's principle).
