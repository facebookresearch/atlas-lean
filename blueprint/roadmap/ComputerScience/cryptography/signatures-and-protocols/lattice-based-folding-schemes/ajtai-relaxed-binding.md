# Relaxed binding of Ajtai commitments with challenge-difference openings

Let $q>2$ be prime, $R_q=\mathbb Z_q[X]/(X^{2^j}+1)$, $\mathcal{C}\subseteq R_q$ a finite strong sampling set and $B>0$. The Ajtai commitment to $w\in R_q^{m}$ under $A\in R_q^{\kappa\times m}$ is $Aw$. Call $(w,c)$ with $c$ a difference of two distinct elements of $\mathcal{C}$ a *relaxed opening* of $C\in R_q^{\kappa}$ with norm bound $B$ if $Aw=cC$ and $\|w\|_\infty< B$, with norms taken on centered coefficient representatives. Put $\beta=2B\max_{c\in\mathcal{C}-\mathcal{C}}\|c\|_{\mathrm{op}}$.

1. For every $A$, if $(w,c)$ and $(w',c')$ are relaxed openings of the same $C$ with $c'w\ne cw'$, then $z=c'w-cw'$ is a solution to Module-SIS with norm bound $\beta$: $z\ne0$, $Az=0$ and $\|z\|_\infty<\beta$.
2. Let $A$ be uniform on $R_q^{\kappa\times m}$. Take a class of algorithms that output a commitment and two openings (given $A$), and a class of Module-SIS solvers (given $A$), such that following any algorithm of the first class by the map to $z=c'w-cw'$ gives a solver of the second. If every solver of the second class outputs a solution to Module-SIS with norm bound $\beta$ with probability at most $\varepsilon$, then every algorithm of the first class outputs two relaxed openings of one commitment as in part 1 with probability at most $\varepsilon$.

## Remarks

**The source's claims beyond the statement above.** Boneh and Chen, LatticeFold (IACR ePrint 2024/257), Section 2.3: "Let $\mathcal C\subset R_q$ be a strong sampling set with expansion factor $T$. We say that the pair $(\Delta,\vec x)\in(\mathcal C-\mathcal C)\times R^m$ is a $B$-weak opening of $cm$ if $\Delta\cdot cm=A\vec x \bmod q$ and $\|\vec x\|_\infty<B$. We say that the commitment scheme is $B$-relaxed binding if it is infeasible to find two $B$-weak openings $(\Delta_1,\vec x_1)$, $(\Delta_2,\vec x_2)$ for the same commitment $cm$ such that $\Delta_1\vec x_2\ne\Delta_2\vec x_1$. It is clear that the Ajtai commitment is $B$-relaxed binding if $\mathrm{MSIS}^{\infty,q}_{\kappa,m,4TB}$ is hard."

## Sources

- Dan Boneh, Binyi Chen, "LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems", ASIACRYPT (2025), IACR ePrint 2024/257.
- Dan Boneh, Binyi Chen, "LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems", CRYPTO (2025), IACR ePrint 2025/247.
