# Approximate reconstruction from reads with bounded edit errors

**Model.** Let $X\in\Sigma^n$ be a uniformly random sequence over a finite nonempty alphabet $\Sigma$. Shotgun sequencing draws $N$ reads of length $L=\lfloor\overline L\ln n\rfloor$ at i.i.d. uniform starting positions, $R_i=X[T_i,T_i+L-1]$. Instead of $R_i$ one receives an arbitrary corrupted read $\widetilde R_i$ with edit distance $\mathrm{ed}(R_i,\widetilde R_i)\le\epsilon L$; nothing else is assumed about the error profile. An *approximate reconstruction algorithm for error rate $\epsilon$ with approximation factor $C$ and failure probability $\delta$* outputs, for all large $n$, with probability at least $1-\delta$ over $X$ and the read positions, a reconstruction $\widehat X$ with $\mathrm{ed}(X,\widehat X)\le C\epsilon n$ for every admissible corruption of the reads at once. Let $N_{\mathrm{cov}}(n,L,\delta)$ be the number of reads needed to cover $X$ with probability $1-\delta$. Constants are functions of the alphabet size $|\Sigma|$.

**Theorem.**

1. There are constants $C$ and $\overline C$ such that for every alphabet $\Sigma$, every $\epsilon>0$, every $\overline L>\overline C/\epsilon$, every $\delta>0$ and every sequence $N$ of numbers of reads with $N_{\mathrm{cov}}(n,L,\delta)/\epsilon<N(n)$ for all large $n$, some algorithm is an approximate reconstruction algorithm for error rate $\epsilon$ with approximation factor $C$ and failure probability $\delta$.
2. There is a constant $\overline C$ such that for every $C>3$ there are constants $\epsilon_0$ and $C'$ such that for every alphabet $\Sigma$ we have $\epsilon_0>0$ and, for every $\epsilon$ with $0<\epsilon<\epsilon_0$, every $\overline L\ge\overline C/\epsilon$, every $\delta>0$ and every sequence $N$ of numbers of reads with $C'N_{\mathrm{cov}}(n,L,\delta)/\epsilon\le N(n)$ for all large $n$, some algorithm is an approximate reconstruction algorithm for error rate $\epsilon$ with approximation factor $C$ and failure probability $\delta$.

## Sources

- Shirshendu Ganguly, Elchanan Mossel, Miklós Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 3, Theorems 3.2 and 3.3, proved in Section 4, <https://doi.org/10.48550/arXiv.1601.07086>.
