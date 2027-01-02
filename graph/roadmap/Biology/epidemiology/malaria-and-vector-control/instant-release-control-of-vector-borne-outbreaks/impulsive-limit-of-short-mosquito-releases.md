# Impulsive limit of short mosquito releases

Let a scalar state $p(t) \in [0, 1]$ (for instance, the frequency of *Wolbachia*-carrying mosquitoes) evolve by

$$p'(t) = f(p(t)) + u(t)\, g(p(t)),$$

where $f, g \in C^1([0, 1])$, $g > 0$ on $[0, 1)$, $f(0) \ge 0$, $f(1) = g(1) = 0$ and $p(0) \in [0, 1)$ (then every $p_\varepsilon$ stays in $[0, 1)$, and $G$ below maps $[0, 1)$ bijectively onto $[0, \infty)$), and the release rate is a sum of short pulses

$$u_\varepsilon(t) = \sum_{i=1}^{n} \frac{c_i}{\varepsilon}\, \mathbf{1}_{[t_i,\, t_i + \varepsilon]}(t), \qquad 0 \le t_1 \le \dots \le t_n,$$

delivering a total amount $c_i$ in the $i$-th release. Let $G(p) = \int_0^p \frac{dq}{g(q)}$ be the antiderivative of $1/g$ vanishing at $0$.

**Proposition (instant-release limit).** As $\varepsilon \to 0$, the solution $p_\varepsilon$ converges pointwise to the solution $p$ of the impulsive system

$$p'(t) = f(p(t)) \quad \text{for } t \ne t_i, \qquad p(t_i^+) = G^{-1}\big(G(p(t_i^-)) + c_i\big), \quad i = 1, \dots, n.$$

## Remarks

**The source's claims beyond the statement above.** In arXiv:2307.11614v1, Sect. 1.2, the source recalls that [5, Prop. 1] proves, in the limit of high birth rates ($b_{M}=b_{M}^{0}/\varepsilon$, $b_{W}=b_{W}^{0}/\varepsilon$, $\varepsilon\to 0$), uniform convergence of the mosquito proportion $p=W/(M+W)$ to what solves a simple equation for the share of Wolbachia-infected mosquitoes, so that (2), the asymptotic system, is $p^{\prime}=f(p)+ug(p)$ with $f(p)=p(1-p)\frac{d_{M}b_{W}^{0}-d_{W}b_{M}^{0}(1-s_{h}p)}{b_{M}^{0}(1-p)(1-s_{h}p)+b_{W}^{0}p}$ and $g(p)=\frac{1}{K}\frac{b_{M}^{0}(1-p)(1-s_{h}p)}{b_{M}^{0}(1-p)(1-s_{h}p)+b_{W}^{0}p}$ (its displayed formulas set inline).

In arXiv:2307.11614v1, Sect. 2.2: $f(p)$ vanishes only at $p^{*}=0$, $p^{*}=1$ and $p^{*}=\theta$ with $0<\theta<1$, the third zero existing only under the further assumption $1-s_{h}<\frac{d_{M}b_{W}^{0}}{d_{W}b_{M}^{0}}<1$, which holds in the source's setting; $\theta$ follows from the parameters as $\theta=\frac{1}{s_{h}}\left(1-\frac{d_{M}b_{W}^{0}}{d_{W}b_{M}^{0}}\right)$.

In arXiv:2307.11614v1, Sect. 3.1, for the sterile insect technique: as $\varepsilon\to 0$ the equation tends to its system (14), $M^{\prime}_{S}(t)=-d_{S}M_{S}(t),\quad t\in[t_{i},t_{i+1}],\quad i=0,\dots,n$ and $M_{S}(t_{i}^{+})=M_{S}(t_{i}^{-})+c_{i},\quad i=1,\dots,n$ (set inline, with the array's alignment marks removed), which the source solves explicitly: from $M_{S}(0)=0$, $M_{S}(t)=\sum\limits_{j=1}^{i}c_{j}e^{-d_{S}(t-t_{j})},\quad t\in[t_{i},t_{i+1}],\quad i=1,\dots,n$ (15).

## Expansion

Outside $[t_i, t_i + \varepsilon]$ the dynamics are $p' = f(p)$. Inside it, compare $p_\varepsilon$ with $z_\varepsilon$ solving $z' = (c_i/\varepsilon)\, g(z)$ from the same state. Both stay bounded by Grönwall's inequality, and $|z_\varepsilon - p_\varepsilon| \le \varepsilon M_f\, e^{c_i L_g} \to 0$, where $M_f = \max |f|$ and $L_g$ is a Lipschitz constant of $g$. Separating variables in the $z$ equation gives $G(z(t_i + \varepsilon)) - G(z(t_i)) = c_i$, which is the jump rule. Between jumps of a bistable $f$, a solution that avoids $\theta$ is monotone, so $F(p(t)) - F(p(t_i^+)) = t - t_i$ with $F' = 1/f$. Differentiating this identity and the jump map gives closed-form sensitivities of $p$ with respect to each release time $t_k$ and amount $c_k$, which the source uses for gradient-based optimization of release schedules.

Proof prerequisites:

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Almeida L, Bellver-Arnau J, Privat Y, Rebelo C. Vector-borne disease outbreak control via instant releases. *Journal of Mathematical Biology* 89(6):63 (2024), Section 1 (equation (3), definitions of $f$ and $g$), Section 2.2 (bistability threshold $\theta$), Section 3, Proposition 1 and equations (8)–(12), Propositions 3–4. <https://doi.org/10.1007/s00285-024-02159-9> (PMCID: PMC11557670)
