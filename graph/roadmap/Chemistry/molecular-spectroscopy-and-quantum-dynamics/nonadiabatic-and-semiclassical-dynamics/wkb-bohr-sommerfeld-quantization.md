# WKB Bohr-Sommerfeld Quantization with Maslov Correction

For a one-dimensional potential well with two simple turning points, the semiclassical eigenvalues are determined by the Bohr-Sommerfeld rule with half-integer Maslov correction, the classical action equalling Planck's constant times an integer plus one half, up to second-order errors.

Let $m>0$ and $V\in C^\infty(\mathbb{R};\mathbb{R})$, and for $\hbar>0$ let $H_\hbar=-\frac{\hbar^2}{2m}\frac{d^2}{dx^2}+V$ on $L^2(\mathbb{R})$. Let $I=[E_1,E_2]$ be a compact energy interval with $\min V<\,E_1$ and $E_2<\liminf_{|x|\to\infty}V(x)$, and assume that for every $E\in I$ the sublevel set $\{x:V(x)\le E\}$ is a single interval $[x_-(E),x_+(E)]$ with $V'(x_-(E))<0<\,V'(x_+(E))$ (two simple turning points). Define the action

$$
\mathcal{S}(E)=\oint p\,dq=2\int_{x_-(E)}^{x_+(E)}\sqrt{2m\bigl(E-V(x)\bigr)}\,dx ,
$$

which is smooth and strictly increasing on $I$ with $\mathcal{S}'(E)$ equal to the classical period. Then there exist $\hbar_0>0$ and $C<\infty$ such that for $0<\hbar<\hbar_0$ the spectrum of $H_\hbar$ in $I$ is discrete and consists of simple eigenvalues $E_n(\hbar)$, indexed by the integers $n\ge0$ for which they lie in $I$, satisfying

$$
\mathcal{S}\bigl(E_n(\hbar)\bigr)=2\pi\hbar\Bigl(n+\frac12\Bigr)+r_n(\hbar),\qquad |r_n(\hbar)|\le C\hbar^2 .
$$

Conversely, every integer $n$ with $2\pi\hbar(n+\tfrac12)$ in the interior of $\mathcal{S}(I)$, at distance more than $C\hbar^2$ from its endpoints, labels exactly one eigenvalue in $I$. The half-integer shift is the Maslov correction: each simple turning point contributes a phase $\pi/4$ through the Airy connection formulas.

## Context

The Bohr-Sommerfeld rule with Maslov correction gives semiclassical vibrational levels of diatomic molecules, Rydberg-Klein-Rees inversion of spectroscopic data into potential curves, and the basis for semiclassical quantization of molecular vibrations.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the classically allowed region one constructs WKB solutions $p(x)^{-1/2}\exp(\pm i\hbar^{-1}\int p\,dx)$ with $O(\hbar)$ error, and in the forbidden regions exponentially decaying WKB solutions. Near each simple turning point a Langer-type change of variables maps the equation uniformly to Airy's equation, and the asymptotics of the Airy function $\mathrm{Ai}$ give the Kramers connection formula that matches the decaying solution to $2p^{-1/2}\cos(\hbar^{-1}\int_{x}^{x_\pm}p\,dx-\pi/4)$. Requiring the solutions connected from both turning points to agree up to sign gives the quantization condition, and a perturbation argument with the Wronskian shows that each approximate eigenvalue has exactly one true eigenvalue within $O(\hbar^2)$ in action. Prerequisites include Airy functions and their asymptotics, uniform turning-point transformations, WKB error bounds, and Sturm-Liouville discreteness and simplicity of eigenvalues below the essential spectrum.

## Sources

- [H. A. Kramers, Wellenmechanik und halbzahlige Quantisierung, Z. Phys. 39, 828-840 (1926)](https://doi.org/10.1007/BF01451751)
