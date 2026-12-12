# Ghirardato–Marinacci comparative ambiguity aversion

Greater ambiguity aversion lowers willingness to bet in biseparable models. For Choquet expected utility this comparison, together with the same utility scale, is sufficient; absolute ambiguity aversion then corresponds to a nonempty core.

**Setting.** Let $S$ be a state space with algebra $\Sigma$, $X$ a consequence set and $\mathcal{F}$ the simple acts. A preference $\succsim$ is biseparable if there are a nonconstant $u:X\to\mathbb{R}$ and a capacity $\rho$ on $\Sigma$ such that a representation $V$ of $\succsim$ satisfies, for $x\succsim y$ and the binary act $xEy$,

$$
V(xEy)=u(x)\rho(E)+u(y)\bigl(1-\rho(E)\bigr).
$$

The relation $\succsim_2$ is more ambiguity averse than $\succsim_1$ if for all acts $f$ and constants $x$, $f\succsim_2x$ implies $f\succsim_1x$, and $f\succ_2x$ implies $f\succ_1x$. A preference is ambiguity averse if it is more ambiguity averse than some subjective expected utility preference.

**Theorem (Ghirardato and Marinacci 2002).** Let $\succsim_1,\succsim_2$ be biseparable and cardinally symmetric, with $(u_i,\rho_i)$. If $\succsim_2$ is more ambiguity averse than $\succsim_1$, then $u_2$ is a positive affine transformation of $u_1$ and $\rho_2(E)\le\rho_1(E)$ for all $E\in\Sigma$. The converse holds when both preferences are Choquet expected utility. In that case, an individual preference is ambiguity averse if and only if the core of its capacity is nonempty.

## Expansion

- Show cardinal symmetry and the comparative relation force equal utilities up to positive affine maps, using constant and binary acts.
- Compare binary bets to obtain $\rho_2\le\rho_1$. When both preferences are Choquet expected utility, integrate the capacity inequality on the upper level sets of each act to obtain the converse.
- For CEU, show domination of $\rho$ by a probability is equivalent to ambiguity aversion relative to SEU.

## Depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Proof depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Sources

- [Ghirardato and Marinacci (2002), Ambiguity Made Precise: A Comparative Foundation, Journal of Economic Theory 102](https://doi.org/10.1006/jeth.2001.2815)
