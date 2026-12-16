# Large-population limit of an individual-based immunotherapy model

Let $\mathcal G$, $\mathcal P$, $\mathcal Z$ and $\mathcal W$ be finite sets of cancer genotypes, cancer phenotypes, T-cell types and cytokine types. The species are the cancer types $(g,p) \in \mathcal G \times \mathcal P$, the T-cell types $z \in \mathcal Z$ and the cytokine types $w \in \mathcal W$. A state $x$ assigns a real number to each species, written $x_{(g,p)}$, $x_z$ and $x_w$, and $\delta_i$ is the unit vector of species $i$.

The parameters are nonnegative real numbers: cancer birth rates $b(p)$, birth-competition coefficients $c_b(p,q)$, natural death rates $d(p)$, death-competition coefficients $c(p,q)$, killing rates $t(z,p)$, switching rates $s^g(p,q)$, cytokine-induced switching rates $s^g_w(p,q)$, mutation probabilities $\mu_g \le 1$, an offspring law $m(a,b)$ on cancer types with $\sum_b m(a,b) = 1$ and $m(a,a) = 0$, T-cell birth and death rates $b(z)$ and $d(z)$, stimulation rates $b(z,p)$ and cytokine decay rates $d(w)$; the cytokine releases $\ell^{\mathrm{kill}}_w(z,p)$ and $\ell^{\mathrm{prod}}_w(z,p)$ are natural numbers. For a state $x$ put $B_p(x) = b(p) - \sum_{(h,q)} c_b(p,q)\,x_{(h,q)}$, $B_p^+ = \max(B_p, 0)$, $B_p^- = \max(-B_p, 0)$ and $S^g_{pq}(x) = s^g(p,q) + \sum_w s^g_w(p,q)\,x_w$.

There are nine kinds of events $e$, each with a rate $r_e(x)$ and a change $\Delta_e$ of the counts:

- clonal birth of $(g,p)$: rate $x_{(g,p)}(1-\mu_g)B_p^+$, change $\delta_{(g,p)}$;
- mutant birth of type $(h,q)$ from $(g,p)$: rate $x_{(g,p)}\,\mu_g\,m((g,p),(h,q))\,B_p^+$, change $\delta_{(h,q)}$;
- death of $(g,p)$: rate $x_{(g,p)}\bigl(d(p) + \sum_{(h,q)} c(p,q)\,x_{(h,q)} + B_p^-\bigr)$, change $-\delta_{(g,p)}$;
- switching of $(g,p)$ to $(g,q)$: rate $x_{(g,p)}\,S^g_{pq}(x)$, change $\delta_{(g,q)} - \delta_{(g,p)}$;
- killing of $(g,p)$ by $z$: rate $x_{(g,p)}\,t(z,p)\,x_z$, change $-\delta_{(g,p)} + \sum_w \ell^{\mathrm{kill}}_w(z,p)\,\delta_w$;
- T-cell birth of $z$: rate $x_z\,b(z)$, change $\delta_z$;
- T-cell death of $z$: rate $x_z\,d(z)$, change $-\delta_z$;
- stimulation of $z$ by $(g,p)$: rate $x_z\,b(z,p)\,x_{(g,p)}$, change $\delta_z + \sum_w \ell^{\mathrm{prod}}_w(z,p)\,\delta_w$;
- decay of $w$: rate $x_w\,d(w)$, change $-\delta_w$.

The mean drift is $F(x) = \sum_e r_e(x)\,\Delta_e$.

On one probability space, for each capacity $K \in \mathbb N$ let $(Y_{K,e})_e$ be unit-rate Poisson processes, one per event: each starts at $0$ almost surely, has nondecreasing right-continuous paths, independent increments, and Poisson increments of mean $t - s$ over $[s,t]$. For each $K$ these processes are independent of one another and of the initial counts $X_K(0)$; nothing is assumed across different capacities. The counts $X_K(t)$, one natural number per species, are measurable at each fixed time, and for $K > 0$ almost every path is measurable and right-continuous on $[0,\infty)$, has event rates $s \mapsto K\,r_e(X_K(s)/K)$ integrable on every $[0,T]$, and satisfies, for all $t \ge 0$,

$$
X_K(t) = X_K(0) + \sum_e Y_{K,e}\Bigl(\int_0^t K\,r_e\bigl(X_K(s)/K\bigr)\,ds\Bigr)\,\Delta_e .
$$

Let $v_0$ be a state with nonnegative entries such that $X_K(0)/K \to v_0$ almost surely as $K \to \infty$. Then there is a function $\mathfrak n$ with $\mathfrak n(0) = v_0$, $\mathfrak n(t) \ge 0$ and $\mathfrak n'(t) = F(\mathfrak n(t))$ for all $t \ge 0$ (the right derivative at $0$); every other such function agrees with $\mathfrak n$ for $t \ge 0$; and for every $T > 0$, almost surely

$$
\lim_{K\to\infty}\ \sup_{0 \le t \le T}\ \max_i \bigl|X_K(t)_i/K - \mathfrak n(t)_i\bigr| = 0 .
$$

## Sources

- Martina Baar, Loren Coquille, Hannah Mayer, Michael Hölzel, Meri Rogava, Thomas Tüting and Anton Bovier, "A stochastic model for immunotherapy of cancer", *Scientific Reports* 6 (2016), 24169, <https://doi.org/10.1038/srep24169>. Preprint version: arXiv:1505.00452 (2015), model definition and Proposition 1, <https://doi.org/10.48550/arXiv.1505.00452>.
