# View-based knowledge interpretations

Let $R$ be a [system of runs](systems-of-runs.md) with processors $p_1, \dots, p_n$ and local histories $h(p_i, r, t)$. Start from a language of *ground formulas*, which state facts about the system that do not involve the processors' knowledge, and close it under the Boolean connectives and, for every formula $\varphi$, processor $p_i$ and subset $G$ of the processors, under the formulas $K_i \varphi$ ($p_i$ knows $\varphi$), $D_G \varphi$ ($G$ has distributed knowledge of $\varphi$), $E_G \varphi$ (everyone in $G$ knows $\varphi$) and $C_G \varphi$ ($\varphi$ is common knowledge in $G$). Write $E_G^1 \varphi = E_G \varphi$ and $E_G^{k+1} \varphi = E_G E_G^k \varphi$ for $k \ge 1$.

A *view function* $v$ for $R$ assigns to every processor $p_i$ and point $(r, t)$ of $R$ a view $v(p_i, r, t)$ in a set $\Sigma$ of views, such that $v(p_i, r, t) = v(p_i, r', t')$ whenever $h(p_i, r, t) = h(p_i, r', t')$. A *view-based knowledge interpretation* is a triple $\mathcal{I} = (R, \pi, v)$, where $\pi$ assigns to every point $(r, t)$ of $R$ and every ground formula $P$ a truth value $\pi(r, t)(P) \in \{\mathrm{true}, \mathrm{false}\}$, and $v$ is a view function for $R$.

The truth of a formula $\varphi$ at a point $(r, t)$ of $R$, written $(\mathcal{I}, r, t) \models \varphi$, is defined by induction on formulas:

1. for a ground formula $P$, $(\mathcal{I}, r, t) \models P$ if and only if $\pi(r, t)(P) = \mathrm{true}$;
2. $(\mathcal{I}, r, t) \models \neg \psi$ if and only if $(\mathcal{I}, r, t) \not\models \psi$, and $(\mathcal{I}, r, t) \models \psi_1 \land \psi_2$ if and only if $(\mathcal{I}, r, t) \models \psi_1$ and $(\mathcal{I}, r, t) \models \psi_2$; the other Boolean connectives, such as $\psi_1 \supset \psi_2$, abbreviate their usual definitions from $\neg$ and $\land$;
3. $(\mathcal{I}, r, t) \models K_i \psi$ if and only if $(\mathcal{I}, r', t') \models \psi$ for every point $(r', t')$ of $R$ with $v(p_i, r, t) = v(p_i, r', t')$;
4. $(\mathcal{I}, r, t) \models E_G \psi$ if and only if $(\mathcal{I}, r, t) \models K_i \psi$ for every $p_i \in G$;
5. $(\mathcal{I}, r, t) \models C_G \psi$ if and only if $(\mathcal{I}, r, t) \models E_G^k \psi$ for every $k > 0$;
6. $(\mathcal{I}, r, t) \models D_G \psi$ if and only if $(\mathcal{I}, r', t') \models \psi$ for every point $(r', t')$ of $R$ with $v(p_i, r, t) = v(p_i, r', t')$ for all $p_i \in G$.

## Depends on

- [Systems of runs](systems-of-runs.md)

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", *Journal of the ACM* 37(3):549–587, 1990, doi:[10.1145/79147.79161](https://doi.org/10.1145/79147.79161); read as [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1), whose page numbers are used: Section 3, p. 5 (the operators $E_G$, $E_G^k$ and $C_G$), and Section 6, pp. 12–13 (the extended language, view functions, view-based knowledge interpretations and the truth clauses (a)–(g)).
