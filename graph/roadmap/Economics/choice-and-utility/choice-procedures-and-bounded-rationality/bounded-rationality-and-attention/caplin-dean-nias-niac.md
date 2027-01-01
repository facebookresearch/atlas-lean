# Caplin–Dean NIAS and NIAC characterization

State-dependent stochastic choice is consistent with optimal costly information acquisition for some cost function exactly when revealed posteriors justify each action and no reassignment of attention across problems raises gross value.

**Setting.** $\Omega$ is finite with prior $\mu$ of full support. A decision problem is a finite action set $A$ with utilities $u(a,\omega)$. Data assign to each $A$ in a finite collection $\mathcal{D}$ conditional choice probabilities $P_A(a\mid\omega)$. For chosen $a$ ($P_A(a)=\sum_\omega\mu(\omega)P_A(a\mid\omega)>0$) the revealed posterior is $\gamma_A^a(\omega)=\mu(\omega)P_A(a\mid\omega)/P_A(a)$, and $Q_A$ is the induced distribution of posteriors. Gross value is $G(A,Q)=\sum_\gamma Q(\gamma)\max_{a\in A}\sum_\omega\gamma(\omega)u(a,\omega)$.

**Axioms.** NIAS: for every $A$, chosen $a$ and $b\in A$, $\sum_\omega\gamma_A^a(\omega)\bigl(u(a,\omega)-u(b,\omega)\bigr)\ge0$. NIAC: for every cycle $A_1,\dots,A_J,A_{J+1}=A_1$ in $\mathcal{D}$,

$$
\sum_{j=1}^{J}G(A_j,Q_{A_j})\ \ge\ \sum_{j=1}^{J}G(A_j,Q_{A_{j+1}}).
$$

**Theorem (Caplin and Dean 2015).** The data satisfy NIAS and NIAC if and only if there is a cost $K$ on Bayes-plausible posterior distributions, with values in $\mathbb{R}\cup\{\infty\}$ and finite at every observed $Q_A$, such that each $Q_A$ maximizes $G(A,Q)-K(Q)$ and each chosen action is optimal at its revealed posterior.

## Depends on

None.

## Proof depends on

None.

## Expansion

- NIAS is exactly optimality of each chosen action given its revealed posterior.
- NIAC is cyclical monotonicity of the assignment from problems to attention strategies.
- An Afriat-type construction (Rockafellar's theorem on cyclically monotone maps) produces finite costs on observed strategies, set to infinity elsewhere, rationalizing the data.

## Sources

- [Revealed Preference, Rational Inattention, and Costly Information Acquisition](https://doi.org/10.1257/aer.20140117) — Caplin, A. and Dean, M. (2015), American Economic Review 105, 2183–2203.
