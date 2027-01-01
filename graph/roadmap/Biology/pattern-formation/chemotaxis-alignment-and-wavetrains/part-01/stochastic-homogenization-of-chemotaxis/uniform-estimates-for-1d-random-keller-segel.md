# Uniform estimates for 1D random Keller–Segel

This page takes the Keller–Segel chemotaxis system on a bounded interval whose cell diffusion and chemotactic sensitivity are rough stationary random fields varying on scale $\varepsilon$. It asks whether the system's weak solutions are well posed, with energy bounds that do not depend on $\varepsilon$.

**Setting.** Cells with density $u^\varepsilon$ move by diffusion and chemotaxis towards a chemoattractant $v^\varepsilon$ in a bounded domain $Q\subset\mathbb R$ (an interval, so $d=1$ and $\nabla=\partial_x$ is the derivative in $x$) whose microstructure is random on scale $\varepsilon$:

$$
\begin{aligned}
\partial_tu^\varepsilon&=\nabla\cdot\big(D_u^\varepsilon(x)\nabla u^\varepsilon-\chi^\varepsilon(x)\,u^\varepsilon\nabla v^\varepsilon\big),\\
\partial_tv^\varepsilon&=\nabla\cdot\big(D_v(x)\nabla v^\varepsilon\big)-\gamma v^\varepsilon+\alpha u^\varepsilon,
\end{aligned}
$$

with no-flux boundary conditions $\partial_xu^\varepsilon=\partial_xv^\varepsilon=0$ on $\partial Q$ and initial data $u^\varepsilon(0)=u_0$, $v^\varepsilon(0)=v_0$.

The random medium works as follows. $(\Omega,P)$ is a probability space, and $\mathcal T(x)$, $x\in\mathbb R$, is a family of invertible measurable maps of $\Omega$ with $\mathcal T(0)$ the identity and $\mathcal T(x_1+x_2)=\mathcal T(x_1)\mathcal T(x_2)$. The measure $P$ is invariant, $P(\mathcal T^{-1}(x)F)=P(F)$, and $(x,\omega)\mapsto\mathcal T(x)\omega$ is jointly measurable, so $\mathcal T$ is a measure-preserving dynamical system. Here $D_u^\varepsilon(x)=\tilde D_u(\mathcal T(x/\varepsilon)\omega)$ and $\chi^\varepsilon(x)=\tilde\chi(\mathcal T(x/\varepsilon)\omega)$ are stationary random fields, with $\tilde D_u,\tilde\chi$ measurable functions on $\Omega$.

**Hypotheses (H).**

- *Coefficients.* $0<d_u^0\le\tilde D_u\le d_u^1$ and $0\le\tilde\chi\le\chi^1$ hold $P$-a.s., with no smoothness assumed.
- *Chemoattractant diffusion.* $D_v\in W^{2,\infty}(Q)$ is uniformly elliptic, $0<d_v^0\le D_v(x)\le d_v^1$.
- *Rates and data.* $\alpha,\gamma>0$, and $u_0\in H^1(Q)$, $v_0\in H^2(Q)$ with $u_0,v_0\ge0$ a.e. in $Q$.

In one dimension no smallness condition on the initial data is assumed.

**Notation and weak solutions.** For $\tau>0$ write $Q_\tau=(0,\tau)\times Q$, write $H^k(Q)$ for the Sobolev spaces of functions with $k$ derivatives in $L^2(Q)$, and write $\langle\cdot,\cdot\rangle_{Q_\tau}$ for the $L^2(Q_\tau)$ pairing. A weak solution is a pair $(u^\varepsilon,v^\varepsilon)$ that satisfies the following, $P$-a.s.:

- $u^\varepsilon\in L^2(0,\tau;H^1(Q))\cap H^1(0,\tau;L^2(Q))$ and $v^\varepsilon\in L^4(0,\tau;W^{1,4}(Q))\cap H^1(0,\tau;L^2(Q))$;
- both components take the initial values $u_0,v_0$ in $L^2(Q)$;
- for all $\phi,\psi\in L^2(0,\tau;H^1(Q))$, $\langle\partial_tu^\varepsilon,\phi\rangle_{Q_\tau}+\langle D_u^\varepsilon\nabla u^\varepsilon-\chi^\varepsilon u^\varepsilon\nabla v^\varepsilon,\nabla\phi\rangle_{Q_\tau}=0$ and $\langle\partial_tv^\varepsilon,\psi\rangle_{Q_\tau}+\langle D_v\nabla v^\varepsilon,\nabla\psi\rangle_{Q_\tau}+\gamma\langle v^\varepsilon,\psi\rangle_{Q_\tau}=\alpha\langle u^\varepsilon,\psi\rangle_{Q_\tau}$.

**Theorem.** Assume (H), $d=1$, and let $\tau>0$. For each $\varepsilon$ there is a unique weak solution, and for $P$-a.s. $\omega\in\Omega$

$$
\begin{aligned}
&\|u^\varepsilon\|_{L^\infty(0,\tau;L^2(Q))}+\|\partial_xu^\varepsilon\|_{L^\infty(0,\tau;L^2(Q))}+\|\partial_tu^\varepsilon\|_{L^2(Q_\tau)}\le C,\\
&\|v^\varepsilon\|_{L^\infty(0,\tau;H^1(Q))}+\|\partial_tv^\varepsilon\|_{L^2(0,\tau;H^1(Q))}+\|\partial_x^2v^\varepsilon\|_{L^\infty(0,\tau;L^2(Q))}\le C,
\end{aligned}
$$

where the constant $C$ is independent of $\varepsilon$.

## Remarks

The source's claims beyond the statement above. These a priori estimates rely only on the boundedness of the coefficients: no differentiability assumption on the diffusion and chemotaxis coefficients of the cells is required (Abstract and Introduction).

## Sources

- Anastasios Matzavinos, Mariya Ptashnyk, "Stochastic homogenization of the Keller-Segel chemotaxis system", arXiv:1310.3430 (2013), Section 2 (model, Assumption 1, Definition 2), Section 3 (Theorem 3), <https://doi.org/10.48550/arXiv.1310.3430>.
