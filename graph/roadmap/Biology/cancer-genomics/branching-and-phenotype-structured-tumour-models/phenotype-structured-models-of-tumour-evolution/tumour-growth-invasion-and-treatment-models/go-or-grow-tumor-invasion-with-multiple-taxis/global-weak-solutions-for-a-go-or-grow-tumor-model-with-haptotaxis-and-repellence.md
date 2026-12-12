# Global weak solutions for a go-or-grow tumor model with haptotaxis and interspecies repellence

**Model.** Tumor cells come in two mutually exclusive phenotypes: migrating cells $m$ and proliferating cells $p$, invading tissue (extracellular matrix) of density $v$. Migrating cells diffuse nonlinearly, climb tissue gradients (haptotaxis) and move away from proliferating cells (unilateral repellence); proliferating cells and tissue do not move. A simplified version of the multiscale model, on a bounded smooth domain $\Omega\subset\mathbb{R}^n$, $n\le3$, is

$$\begin{aligned}\partial_tm&=\nabla\cdot\big(D(m,p,v)\nabla m\big)-\nabla\cdot\Big(\frac{c_1v}{1+v}\,m\nabla v\Big)+\nabla\cdot(c_2\,m\nabla p)+\lambda p-\gamma m,\\ \partial_tp&=\mu p\big(1-(m+p)-\eta_1v\big)-\lambda p+\gamma m,\\ \partial_tv&=-\alpha mv-\beta pv+\mu_v v(1-v),\end{aligned}$$

with no-flux boundary conditions, phenotype switching rates $\lambda$ ($p\to m$) and $\gamma$ ($m\to p$), and all parameters positive. Initial data: $m_0\in C^0(\bar\Omega)$, $p_0,v_0\in W^{1,2}\cap C^0(\bar\Omega)$, all nonnegative.

**Regularized problem.** For $\varepsilon\in(0,1)$ and a fixed $\theta>\max\{2,n\}$, the approximating solutions $(m_\varepsilon,p_\varepsilon,v_\varepsilon)$ solve

$$\begin{aligned}\partial_tm_\varepsilon&=\nabla\cdot\big(D(m_\varepsilon,p_\varepsilon,v_\varepsilon)\nabla m_\varepsilon\big)-\nabla\cdot\Big(\frac{c_1v_\varepsilon}{1+v_\varepsilon}\,m_\varepsilon\nabla v_\varepsilon\Big)+\nabla\cdot(c_2\,m_\varepsilon\nabla p_\varepsilon)+\lambda p_\varepsilon-\gamma m_\varepsilon-\varepsilon m_\varepsilon^\theta,\\ \partial_tp_\varepsilon&=\varepsilon\Delta p_\varepsilon+\mu p_\varepsilon\big(1-(m_\varepsilon+p_\varepsilon)-\eta_1v_\varepsilon\big)-\lambda p_\varepsilon+\gamma m_\varepsilon,\\ \partial_tv_\varepsilon&=\varepsilon\Delta v_\varepsilon-\alpha m_\varepsilon v_\varepsilon-\beta p_\varepsilon v_\varepsilon+\mu_vv_\varepsilon(1-v_\varepsilon),\end{aligned}$$

with homogeneous Neumann conditions for all three components and initial data $(m_{0\varepsilon},p_{0\varepsilon},v_{0\varepsilon})$ that are $C^3(\bar\Omega)$, positive on $\bar\Omega$ and satisfy the Neumann condition, and that converge as $\varepsilon\to0$: $m_{0\varepsilon}\to m_0$ in $C^0(\bar\Omega)$ and $p_{0\varepsilon}\to p_0$, $v_{0\varepsilon}\to v_0$ in $W^{1,2}(\Omega)\cap C^0(\bar\Omega)$. Set

$$A=\max\Big\{\sup_{\varepsilon\in(0,1)}\|p_{0\varepsilon}\|_{L^\infty(\Omega)},\,1-\frac\lambda\mu,\,\frac\gamma\mu\Big\},\qquad L=\max\Big\{\sup_{\varepsilon\in(0,1)}\|v_{0\varepsilon}\|_{L^\infty(\Omega)},\,1\Big\},\qquad B=\max\Big\{\sup_{\varepsilon\in(0,1)}\int_\Omega m_{0\varepsilon},\,\frac{\lambda A|\Omega|}{\gamma}\Big\},$$

and assume the families are bounded, $\sup_{\varepsilon\in(0,1)}\|p_{0\varepsilon}\|_{L^\infty(\Omega)}<\infty$, $\sup_{\varepsilon\in(0,1)}\|v_{0\varepsilon}\|_{L^\infty(\Omega)}<\infty$ and $\sup_{\varepsilon\in(0,1)}\int_\Omega m_{0\varepsilon}<\infty$, so that $A$, $L$ and $B$ are finite; they bound $p_\varepsilon\le A$, $v_\varepsilon\le L$ and $\int_\Omega m_\varepsilon(\cdot,t)\le B$ for all $t$ and $\varepsilon$. Assumption (3.5) on the diffusivity: for any $A>0$ and $L>0$ there exist positive constants $C_1$, $C_2$ such that $D\in C^3([0,\infty)^3)\cap W^{2,\infty}\big([0,\infty)\times[0,A]\times[0,L]\big)$ and $0<C_2\le D(m,p,v)\le C_1$ for all $(m,p,v)\in[0,\infty)\times[0,A]\times[0,L]$.

**Theorem.** Let (3.5) hold for all $A,L>0$, and let $C_2$ be its constant for $A$, $L$ as above. If the repellence sensitivity is small, $0<c_2<\dfrac{4\gamma C_2}{\mu A^2}$, there is a global weak solution (the source's Definition 3.1), which moreover satisfies

$$m\in L^\infty\big((0,\infty);L^1(\Omega)\big),\qquad p,v\in L^\infty\big(\Omega\times(0,\infty)\big),$$

and, for the approximating solutions, $\int_\Omega m_\varepsilon(\cdot,t)\le B=\max\{\sup_{\varepsilon}\int_\Omega m_{0\varepsilon},\ \lambda A|\Omega|/\gamma\}$ for all $t$ and $\varepsilon$ (the source's (3.15)).

## Remarks

In arXiv:2005.01444 (v1) the source states that $A$, $L$ and $B$ are finite due to the convergence (3.11) of the data (proof of Lemma 3.4, p. 10), and its Theorem 3.2 takes $C_2$ from (3.5) for these $A$ and $L$ (p. 9). Convergence as $\varepsilon\to0$ does not bound the families on all of $(0,1)$; see the Expansion.

## Expansion

The ODEs for $p$ and $v$ give the pointwise bounds $p\le A$, $v\le L$ by comparison, and integrating the $m$ equation gives the $L^1$ bound because switching to the proliferating state removes mass at rate $\gamma m$ while supply is at most $\lambda A$. Since $p$ and $v$ do not diffuse, their gradients must be controlled through their own equations. The key estimate is an energy functional

$$\int_\Omega m\ln m+\int_\Omega\frac{|\nabla v|^2}{1+v}+\int_\Omega|\nabla p|^2,$$

whose dissipation controls $D|\nabla m|^2/m$, $m|\nabla v|^2/(1+v)^2$ and $m|\nabla p|^2$ uniformly for a regularized problem. The smallness condition $c_2<4\gamma C_2/(\mu A^2)$ is what lets the repellence cross term be absorbed in this estimate; compactness then passes to the limit in the regularization. Simulations of the full model compare it with a variant in which repellence is mediated by a diffusing chemorepellent.

The following is derived here, not stated in the source. Convergence as $\varepsilon\to0$ does not bound the families on all of $(0,1)$: adding the constant $\varepsilon/(1-\varepsilon)$ to an admissible family keeps (3.10)–(3.11) and makes $A$, $L$ and $B$ infinite. The bound uses $\sup_\varepsilon\int_\Omega m_{0\varepsilon}$, not $\int_\Omega m_0$: an approximating family with $\int_\Omega m_{0\varepsilon}>\max\{\int_\Omega m_0,\ \lambda A|\Omega|/\gamma\}$ violates the bound $\int_\Omega m_\varepsilon\le\max\{\int_\Omega m_0,\ \lambda A|\Omega|/\gamma\}$ as $t\to0^+$. The condition $\int_\Omega m_{0\varepsilon}>\int_\Omega m_0$ alone is not enough: if $\int_\Omega m_{0\varepsilon}<\lambda A|\Omega|/\gamma$, that bound still holds for small $t$.

## Sources

- Niklas Kolbe, Nikolaos Sfakianakis, Christian Stinner, Christina Surulescu and Jonas Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", Discrete and Continuous Dynamical Systems – B 26 (2021), 443–481, <https://doi.org/10.3934/dcdsb.2020284>; numbering, page numbers and quotations as in arXiv:2005.01444 (v1), the version read: Section 3, system (3.1)–(3.3), assumption (3.5), Theorem 3.2 (p. 9), Definition 3.1 (weak solutions), the regularized problem (3.9)–(3.11) (p. 9), Lemma 3.4 with its proof (bounds (3.13)–(3.15), p. 10) and Proposition 3.6, <https://doi.org/10.48550/arXiv.2005.01444>.
