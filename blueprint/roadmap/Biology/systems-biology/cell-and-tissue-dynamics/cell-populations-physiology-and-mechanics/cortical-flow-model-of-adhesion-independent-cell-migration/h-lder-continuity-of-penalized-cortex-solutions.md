# Hölder continuity of penalized cortex solutions

This page concerns the regularity of global solutions of the elastic-cortex model of adhesion-independent cell migration, where the channel walls are softened by an obstacle potential. It asks how continuous these solutions are in the actin variable and in time.

**Model.** A cell confined between two plates is represented by its actin cortex, a closed curve $X(\cdot,t) : \mathbb{T} \to \mathbb{R}^2$ parametrized by the amount of actin $s \in \mathbb{T} = [0,1)$, whose total is normalized to $1$. The cortex resists stretching but not compression, the cytoplasm has a constant excess pressure $p>0$, and the channel $\Omega_c$ is softened by an obstacle potential $W_\delta = (\delta + \rho_\delta * \mathbf{1}_{\Omega_c})^{-1}$. Here $\delta>0$ measures the softness of the walls, $\mathbf{1}_{\Omega_c}$ is the indicator function of $\Omega_c$, $\rho_\delta$ is a positive regularization kernel that approximates the Dirac delta as $\delta\to 0$, and $*$ is convolution. Net polymerization at rate $g(s,t)$ per actin unit, with $\int_{\mathbb{T}} g\,ds = 0$, drives a cortical flow, and a compensating force with density $F_{\rm comp}(s,t)$ and total $\int_{\mathbb{T}} F_{\rm comp}\,ds = -\int_{\mathbb{T}} X g\,ds$ removes the net motion of a free cell. Combining both into a flow operator $S_{\rm flow}$, defined by $\partial_s S_{\rm flow}[X] = \partial_s X\int_0^s g\,d\sigma - F_{\rm comp}$, friction with the surrounding fluid gives the degenerate parabolic system

$$\partial_t X + \partial_s\big(S_{\rm flow}[X]\big) = \partial_s\Big((|\partial_s X|-1)_+\frac{\partial_s X}{|\partial_s X|}\Big) - p\,\partial_s X^\perp - \nabla W_\delta(X), \qquad X(\cdot,0) = X^0 ,$$

with initial curve $X^0$, $(a)_+ = \max(a,0)$ and $(a,b)^\perp = (-b,a)$.

**Notation.** $L^2 = L^2(\mathbb{T})^2$ and $H^1 = H^1(\mathbb{T})^2$, with norms $\|\cdot\|_{L^2}$ and $\|\cdot\|_{H^1}$, and $\mathbb{R}_+ = [0,\infty)$. $H^1_{\rm loc}(\mathbb{R}_+; L^2)$ is the space of maps $t \mapsto X(\cdot,t) \in L^2$ that are $H^1$ in time on every bounded time interval. $L^\infty_{\rm loc}(\mathbb{R}_+; H^1)$ is the space of maps $t \mapsto X(\cdot,t) \in H^1$ that are bounded on every bounded time interval.

**Assumptions.** (A1) $p < 2\pi$. (A2) $\|S_{\rm flow}[X]\|_{L^2} \le c\|X\|_{L^2}$ and $\|\partial_s S_{\rm flow}[X]\|_{L^2} \le c\|X\|_{H^1}$ for a constant $c$. (A3) $\Omega_c$ has smooth boundary and $x\cdot\nabla W_\delta(x) \ge 0$ for small $\delta$. (A4) $X^0 \in H^1(\mathbb{T})^2$ with $X^0(\mathbb{T}) \subset \Omega_c$.

**Proposition.** Under (A1)–(A4) and for $\delta$ small, let $X_\delta \in H^1_{\rm loc}(\mathbb{R}_+; L^2) \cap L^\infty_{\rm loc}(\mathbb{R}_+; H^1)$ be a global solution of the system above, with bounds uniform in $\delta$. It is Hölder continuous with exponent $\tfrac12$ in $s$ and $\tfrac14$ in $t$.

## Expansion

A modified Morrey inequality gives this Hölder continuity, and with it the equicontinuity of the solutions.

## Sources

- G. Jankowiak, D. Peurichard, A. Reversat, C. Schmeiser and M. Sixt, "Modelling adhesion-independent cell migration", arXiv:1903.09426 (2019), Remark 1, <https://doi.org/10.48550/arXiv.1903.09426>.
