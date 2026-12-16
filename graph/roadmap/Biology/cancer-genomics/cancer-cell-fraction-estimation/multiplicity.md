# Multiplicity

For depth $n>0$, variant count $0\le r\le n$, copy number $C\in\mathbb N$ and real $\rho$,
the integer multiplicity is $m=\max\{1,\operatorname{round}((r/(n\rho))(\rho C+2(1-\rho)))\}$.
Rounding chooses the nearest integer, with half-integer ties rounded up. The intended purity
range is $0\lt \rho\le1$; the formula is total, with $m=1$ at $\rho=0$.
