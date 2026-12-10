# Riccati-inequality observer for mass-action epidemic models

Many compartmental and networked epidemic models (SIR, SEIR, SIDARTHE and their metapopulation versions) have the form

$$ \dot x = A x + G f(Hx), \qquad y = C x, $$

with state $x(t) \in \mathcal X \subset \mathbb R^{n_x}$ on a bounded domain, measured output $y \in \mathbb R^{n_y}$, matrices $A \in \mathbb R^{n_x\times n_x}$, $G \in \mathbb R^{n_x\times n_f}$, $H \in \mathbb R^{k\times n_x}$, $C \in \mathbb R^{n_y\times n_x}$, and a polynomial (mass-action) nonlinearity $f$, which is Lipschitz on $\mathcal X$: $\|f(Hx) - f(H\hat x)\| \le \ell \|H(x - \hat x)\|$. Assume $(A, C)$ is detectable.

**Observer.** With gains $J, L \in \mathbb R^{n_x\times n_y}$ and $K \in \mathbb R^{k\times n_y}$, set $M = A - LCA - JC$, $N = I - LC$ and

$$ \dot z = M z + (ML + J) y + N G f(v), \qquad v = H\hat x + K(y - C\hat x), \qquad \hat x = z + L y . $$

The estimation error $e = x - \hat x$ obeys $\dot e = M e + NG\,[f(Hx) - f(v)]$. Since $Hx - v = (H - KC)e$, the Lipschitz bound on $\mathcal X$ gives $\|f(Hx(t)) - f(v(t))\| \le \ell \|(H - KC) e(t)\|$ when $v(t) \in H(\mathcal X)$, that is, when $v(t) = H\xi$ for some $\xi \in \mathcal X$.

**Theorem (Lipschitz criterion).** Assume $\|f(Hx(t)) - f(v(t))\| \le \ell \|(H - KC) e(t)\|$ for all $t \ge 0$ (the source's property (13), the hypothesis of its Theorem 1; it holds, for example, when $v(t) \in H(\mathcal X)$ for all $t \ge 0$). If there are $P \succ 0$ and gains $J, L, K$ with

$$ M^{\top} P + P M + P N G G^{\top} N^{\top} P + \ell^2 (H - KC)^{\top}(H - KC) \prec 0, $$

then the error dynamics is asymptotically stable. This algebraic Riccati inequality holds if and only if there are $P, Q \succ 0$, $K$ and $R, S \in \mathbb R^{n_x\times n_y}$ such that the linear matrix inequalities

$$ \begin{pmatrix} \operatorname{sym}(PA - RCA - SC) + Q & (P - RC) G \\ G^{\top}(P - RC)^{\top} & -I \end{pmatrix} \prec 0, \qquad \begin{pmatrix} -Q & (H - KC)^{\top} \\ H - KC & -\ell^{-2} I \end{pmatrix} \preceq 0 $$

are feasible, with $\operatorname{sym}(X) = X + X^{\top}$; the gains are then $J = P^{-1} S$ and $L = P^{-1} R$.

**Theorem (generalized Lipschitz criterion).** If instead $\|f(Hx) - f(H\hat x)\|_V \le \|H(x - \hat x)\|_W$ on $\mathcal X$ for some $V, W \succ 0$ (where $\|a\|_V^2 = a^{\top} V a$), and correspondingly $\|f(Hx(t)) - f(v(t))\|_V \le \|(H - KC)e(t)\|_W$ for all $t \ge 0$ (again automatic when $v(t) \in H(\mathcal X)$), the same conclusion holds under

$$ M^{\top} P + P M + P N G V^{-1} G^{\top} N^{\top} P + (H - KC)^{\top} W (H - KC) \prec 0, $$

equivalently the LMIs above with $-I$ replaced by $-V$ and $-\ell^{-2} I$ by $-W^{-1}$.

## Remarks

The source writes "The Lipschitz property (2) results in $\|\tilde{f}\|\leq\ell\|(H-KC)e\|$" (13), where $\tilde{f}=f(Hx)-f(H\hat{x}+K(y-C\hat{x}))$ (Section IV-B), its property (2) being the Lipschitz bound on $\mathcal X$ (Section II-A), and its Theorem 1 holds "Subject to the Lipschitz property (13)" (Section V-A); the first claim fails, see the Expansion. Its Theorems 1 and 3 conclude "then the error dynamics (16) is asymptotically stable", (16) being the equation for $\dot e$ above (Section V).

Its proof of Theorem 3 reads "By using Lemma 2 in (18), it is straightforward to see that $\dot{V}<0$ if (22) holds", where its Lemma 2 states $2\xi^{\top}\Gamma^{\top}\tilde{f}\leq\|\Gamma\xi\|_{V^{-1}}^{2}+\|\xi\|_{W}^{2}$ for $\xi=H(x-\hat{x})$, $\tilde{f}=f(Hx)-f(H\hat{x})$ and $x,\hat{x}\in\mathcal{X}$, and (18) is $\dot V=e^{\top}(M^{\top}P+PM)e+2e^{\top}PNG\tilde{f}$ with $\tilde{f}=f(Hx)-f(H\hat{x}+K(y-C\hat{x}))$ (Section V).

## Expansion

The quadratic incidence terms make the global Lipschitz constant of an epidemic model on its compact simplex large, so the classical Luenberger-type Lipschitz criteria are infeasible. The observer gains two extra levers. The feedforward injection $Ly$ multiplies the nonlinearity in the error equation by $N = I - LC$, which can shrink or annihilate the directions in which $G$ acts; the innovation $K(y - C\hat x)$ inside $f$ replaces $H$ by $H - KC$ in the Lipschitz bound. With $V(e) = e^{\top} P e$ and Young's inequality $2 e^{\top} P N G \tilde f \le e^{\top} P N G G^{\top} N^{\top} P e + \|\tilde f\|^2$, the Riccati inequality makes $\dot V$ negative definite. The generalized version uses the lemma $2\xi^{\top}\Gamma^{\top}\tilde f \le \|\Gamma\xi\|^2_{V^{-1}} + \|\xi\|^2_W$ for $\xi = H(x - \hat x)$. A Schur complement with the substitutions $R = PL$, $S = PJ$ linearizes the inequality. The paper applies the design to the SIDARTHE-V COVID-19 model. These are Theorem 1, Corollary 1.1, Lemma 2, Theorem 3 and Corollary 3.1 of the source.

Derived here, not stated in the source: the Lipschitz property on $\mathcal X$ does not give (13). Take $n_x=n_y=n_f=k=1$, $A=-1$, $G=H=C=1$, $f(s)=s^2$ and $\mathcal X=[0,1]$, on which $f$ is Lipschitz with $\ell=2$; $(A,C)$ is detectable, and $x(t)\equiv1$ is a solution in $\mathcal X$. With $K=2$ and $z(0)=-L$, so that $\hat x(0)=0\in\mathcal X$, the innovation term gives $v(0)=\hat x(0)+K(y(0)-C\hat x(0))=2\notin H(\mathcal X)$, and $|f(Hx(0))-f(v(0))|=|1-4|=3$, while $\ell\,|(H-KC)e(0)|=2\,|(1-2)\cdot1|=2$.

Derived here, not stated in the source: in (18) the nonlinearity enters as $\tilde f=f(Hx)-f(v)$, and completing the square as in the proof of Lemma 2, with $G^{\top}N^{\top}Pe$ in place of $\Gamma\xi$, gives $2e^{\top}PNG\tilde f\le\|G^{\top}N^{\top}Pe\|^2_{V^{-1}}+\|\tilde f\|^2_V$. So the step from (18) and (22) to $\dot V<0$ uses $\|f(Hx(t))-f(v(t))\|_V\le\|(H-KC)e(t)\|_W$, the hypothesis of the generalized criterion above, which the generalized Lipschitz property gives when $v(t)\in H(\mathcal X)$.

## Sources

- M. U. B. Niazi and K. H. Johansson, *Observer Design for the State Estimation of Epidemic Processes*, arXiv:2207.11977 (2022), Section "Proposed Observer Design", Theorems 1 and 3, Corollaries 1.1 and 3.1, Lemma 2. <https://doi.org/10.48550/arXiv.2207.11977> Published version: 2022 IEEE 61st Conference on Decision and Control (CDC) (2022) 4325–4332, <https://doi.org/10.1109/cdc51059.2022.9993275>.
