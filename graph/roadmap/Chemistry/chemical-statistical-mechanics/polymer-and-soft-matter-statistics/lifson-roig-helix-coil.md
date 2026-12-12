# Lifson-Roig Helix-Coil Transfer-Matrix Theorem

In the Lifson-Roig model of a polypeptide, the partition function of $n$ residues is a product of $3\times 3$ transfer matrices, and in the long-chain limit the free energy per residue and the helical fraction are governed by the Perron root $\lambda_1(w,v)$ of $\lambda^3-(1+w)\lambda^2+(w-v)\lambda+v(w-v)=0$.

Fix weights $w>0$ and $v>0$. A conformation of a chain of $n\ge 1$ residues is a word $s_1\cdots s_n$ over $\{h,c\}$ (helix, coil), padded with $s_0=s_{n+1}=c$. Residue $i$ receives weight $1$ if $s_i=c$, weight $w$ if $s_{i-1}=s_i=s_{i+1}=h$, and weight $v$ if $s_i=h$ and at least one of $s_{i-1},s_{i+1}$ equals $c$. Let $Z_n(w,v)$ be the sum over all $2^n$ conformations of the product of residue weights. With the states ordered as $(hh,\,ch,\,c)$, define

$$
M=\begin{pmatrix} w & 0 & v\\ v & 0 & v\\ 0 & 1 & 1\end{pmatrix}.
$$

Then:

1. For every $n\ge 1$,

    $$
    Z_n(w,v)=\begin{pmatrix}0&1&1\end{pmatrix} M^n \begin{pmatrix}0\\0\\1\end{pmatrix}.
    $$

2. $M^2$ has all entries positive, so by the Perron-Frobenius theorem $M$ has a simple real eigenvalue $\lambda_1>0$ strictly larger in modulus than its other eigenvalues; $\lambda_1$ is the largest real root of $\det(\lambda I-M)=\lambda^3-(1+w)\lambda^2+(w-v)\lambda+v(w-v)$.

3. $\lim_{n\to\infty}\frac{1}{n}\ln Z_n(w,v)=\ln\lambda_1(w,v)$.

4. Let $\theta_n$ be the expected fraction of helical residues under the Boltzmann weights. Then

    $$
    \lim_{n\to\infty}\theta_n=\left(w\frac{\partial}{\partial w}+v\frac{\partial}{\partial v}\right)\ln\lambda_1(w,v).
    $$

5. In the noncooperative case $v=w$ one has $\lambda_1=1+w$ and the limiting helical fraction is $w/(1+w)$.

## Context

The Lifson-Roig model is the standard nearest-neighbour statistical model of the alpha-helix to coil transition, with $v$ measuring the cost of helix nucleation. For small $v$ it reproduces Zimm-Bragg behaviour with the approximate correspondence $s\approx w/(1+v)$, $\sigma\approx v^2/(1+v)^4$ noted by Qian and Schellman.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 follows by encoding the pair $(s_{i-1},s_i)$ as a state, writing the residue weight as a transition from $(s_{i-1},s_i)$ to $(s_i,s_{i+1})$, and lumping the states $cc$ and $hc$, which have identical outgoing weights; the boundary vectors encode $s_0=s_{n+1}=c$, and the cases $n=1,2$ give $1+v$ and $(1+v)^2$. Item 2 is the computation of $M^2$ and of the characteristic polynomial, and item 3 follows from the spectral decomposition since both boundary vectors have positive overlap with the Perron eigenvectors. Item 4 uses that $\ln Z_n$ is convex in $(\ln w,\ln v)$, that its gradient gives the expected numbers of $w$- and $v$-residues, and that pointwise limits of convex functions have convergent derivatives where the limit is differentiable ($\lambda_1$ is analytic as a simple root). Prerequisites: Perron-Frobenius for primitive matrices, the lumping lemma for transfer matrices, and differentiation of convex limits.

## Sources

- S. Lifson and A. Roig, On the theory of helix-coil transition in polypeptides, J. Chem. Phys. 34 (1961) 1963-1974, [doi:10.1063/1.1731802](https://doi.org/10.1063/1.1731802)
