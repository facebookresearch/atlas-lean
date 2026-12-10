# Constant-term extraction of exponents in the negacyclic ring

Let $d=2^j$ with $j\ge1$, $d'=d/2$, $\mathcal{R}_q=\mathbb{Z}_q[X]/(X^{d}+1)$, and let $\mathcal{M}=\{0,1,X,\dots,X^{d-1}\}\subseteq\mathcal{R}_q$ be the monomials with coefficient one together with $0$. For an integer $a\in(-d,d)$ set $\exp(a)=\mathrm{sgn}(a)X^{a}$, which lies in $\mathcal{M}$ (for $a<0$, $-X^{a}=X^{a+d}$), and let $\mathrm{EXP}(a)=\{\exp(a)\}$ for $a\ne0$ and $\mathrm{EXP}(0)=\{0,1,X^{d'}\}$. Define

$$
\psi=\sum_{1\le i<d'}i\cdot\bigl(X^{-i}+X^{i}\bigr)\in\mathcal{R}_q .
$$

For every integer $t\in(-d',d')$ and every $b\in\mathrm{EXP}(t)$, $\mathrm{ct}(b\cdot\psi)=t \bmod q$. Conversely, assume $q\ge d-1$, so that the $d-1$ integers in $(-d',d')$ are distinct modulo $q$; then if some $b\in\mathcal{M}$ satisfies $\mathrm{ct}(b\cdot\psi)=a$ for a residue $a\in\mathbb{Z}_q$, there is an integer $t\in(-d',d')$ with $t\equiv a\pmod q$ and $b\in\mathrm{EXP}(t)$. Hence a range claim $a\in(-d',d')$ is certified by exhibiting $b$ with both $b\in\mathcal{M}$ and $\mathrm{ct}(b\psi)=a$; monomiality of a committed $b$ alone says nothing about a separately claimed $a$.

## Proof sketch

Multiplying by $b\in\mathcal{M}\setminus\{0\}$ rotates the coefficients of $\psi$ and flips the signs of those that wrap around, so $\mathrm{ct}(b\psi)$ is, up to sign, one coefficient of $\psi$ and lies in $(-d',d')$; for $b=0$ it is $0$. For $a\ne0$ in that range, the only monomial term of $\psi$ that $\exp(a)$ moves to the constant position contributes exactly $a$. The constant term vanishes exactly for $b=0$, $b=1$ and $b=X^{d'}$, which gives $\mathrm{EXP}(0)$, and inspecting which rotation produces each nonzero value gives $b=\exp(a)$. The converse uses $q\ge d-1$: over $\mathbb{Z}$, $\mathrm{ct}(X^{k}\psi)$ is $k$ for $0\le k<d'$, $0$ for $k=d'$ and $k-d$ for $d'<k<d$, so for $q=3$ and $d=8$ the monomial $X^{3}$ has constant term $3\equiv0$ but $X^{3}\notin\mathrm{EXP}(0)$. The source states the lemma with only $q>2$ prime in force.

## Expansion

Statement prerequisites:

- [Strong sampling sets of short challenges in power-of-two cyclotomic rings](short-challenge-sets.md)

## Sources

- Dan Boneh, Binyi Chen, "LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems", CRYPTO (2025), IACR ePrint 2025/247, Section 2 (Lemma 2.2 and the definitions of $\mathcal{M}$, $\exp$ and $\mathrm{EXP}$).
