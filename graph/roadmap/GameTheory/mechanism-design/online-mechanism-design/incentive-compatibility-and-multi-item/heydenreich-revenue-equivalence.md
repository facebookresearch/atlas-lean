# Graph characterization of revenue equivalence

Heydenreich, Müller, Uetz and Vohra characterized revenue equivalence for arbitrary type spaces through a network: an implementable allocation rule has payments unique up to a constant exactly when, in its type graph, the shortest-path distance from one type to another is the negative of the distance back.

**Setting.** Consider one agent (for several agents, fix the others' reports, as in dominant-strategy design) with a nonempty type set $T$, an outcome set $A$ and a valuation $v:A\times T\to\mathbb{R}$. An allocation rule $f:T\to A$ is implementable if there is a payment function $p:T\to\mathbb{R}$ with

$$
v(f(t),t)-p(t)\ge v(f(s),t)-p(s)\qquad\text{for all }s,t\in T .
$$

The type graph of $f$ is the complete directed graph on $T$ with edge lengths $\ell(s,t)=v(f(t),t)-v(f(s),t)$, and $d(s,t)$ is the infimum of the lengths of finite paths from $s$ to $t$. Implementability is equivalent to the absence of negative cycles, and then every payment function satisfies $p(t)-p(s)\le\ell(s,t)$, so $-d(t,s)\le p(t)-p(s)\le d(s,t)$ and $d(s,t)+d(t,s)\ge 0$. The rule $f$ satisfies revenue equivalence if any two payment functions implementing it differ by a constant.

**Theorem (Heydenreich, Müller, Uetz and Vohra 2009).** An implementable allocation rule $f$ satisfies revenue equivalence if and only if

$$
d(s,t)=-d(t,s)\qquad\text{for all }s,t\in T .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- If $d(s,t)+d(t,s)=0$ for all pairs, the bounds $-d(t,s)\le p(t)-p(s)\le d(s,t)$ force $p(t)-p(s)=d(s,t)$, so payments are unique up to the constant $p(s)$.
- Conversely, for a fixed root $r$, both $p_1(t)=d(r,t)$ and $p_2(t)=-d(t,r)$ implement $f$, since each satisfies the triangle inequalities $p(t)-p(s)\le\ell(s,t)$.
- If $d(r,t)+d(t,r)>0$ for some $t$, then $p_1$ and $p_2$ differ by a non-constant amount, violating revenue equivalence; choosing $r=s$ gives the condition for every pair.

## Sources

- [Heydenreich, Müller, Uetz and Vohra, Characterization of Revenue Equivalence, Econometrica 77 (2009), 307-316](https://doi.org/10.3982/ecta7168)
