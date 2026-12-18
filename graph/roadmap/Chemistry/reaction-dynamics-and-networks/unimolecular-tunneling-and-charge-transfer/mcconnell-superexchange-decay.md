# McConnell Superexchange Bridge-Length Decay Law

For donor and acceptor coupled through a uniform tight-binding bridge of $N$ sites lying an energy $\Delta>2b$ above the tunneling energy, the effective coupling is exactly $t_Dt_A(-1)^N\sinh\eta/(b\sinh((N+1)\eta))$ with $\cosh\eta=\Delta/(2b)$, so transfer rates decay exponentially in $N$.

Let $N\ge 1$, let the bridge Hamiltonian $H_B$ be the $N\times N$ symmetric tridiagonal matrix with diagonal entries $\varepsilon_B$ and off-diagonal entries $b>0$, and let the donor couple only to bridge site $1$ with coupling $t_D$ and the acceptor only to site $N$ with coupling $t_A$, where $t_D,t_A\in\mathbb{R}\setminus\{0\}$. At tunneling energy $E$ with $\Delta=\varepsilon_B-E>2b$ (so $E$ lies below the bridge band and $E-H_B$ is invertible), the Löwdin-partitioned effective donor–acceptor coupling is

$$
V_{\mathrm{eff}}(N)=t_Dt_A\,\big[(E-H_B)^{-1}\big]_{1N}.
$$

**Statement.** Let $\eta=\operatorname{arccosh}(\Delta/(2b))>0$. Then:

1. Exact formula:

    $$
    V_{\mathrm{eff}}(N)=(-1)^N\,\frac{t_Dt_A\,\sinh\eta}{b\,\sinh\big((N+1)\eta\big)} .
    $$

2. Exponential decay: $\ln|V_{\mathrm{eff}}(N)|=-N\eta+\ln\big(|t_Dt_A|(1-e^{-2\eta})/b\big)+o(1)$ as $N\to\infty$, so any rate proportional to $|V_{\mathrm{eff}}|^2$ with $N$-independent nuclear factor decays as $e^{-\beta_{\mathrm{site}}N}$ with $\beta_{\mathrm{site}}=2\eta$.
3. McConnell limit: for fixed $N$, $V_{\mathrm{eff}}(N)\big/\big[(-1)^N(t_Dt_A/\Delta)(b/\Delta)^{N-1}\big]\to 1$ as $b/\Delta\to 0$, and $2\eta-2\ln(\Delta/b)\to 0$ as $b/\Delta\to 0$.

## Context

McConnell's superexchange law explains the exponential distance dependence of electron and hole transfer through molecular bridges, proteins and DNA, with the decay constant set by the bridge energy gap and the inter-site coupling.

## Depends on

None.

## Proof depends on

None.

## Expansion

The matrix $M=E-H_B$ is tridiagonal Toeplitz with diagonal $-\Delta$ and off-diagonal $-b$; its $(1,N)$ cofactor is $(-b)^{N-1}$ up to sign, giving $[M^{-1}]_{1N}=b^{N-1}/\det M$. The determinant satisfies the three-term recurrence $D_N=\Delta D_{N-1}-b^2D_{N-2}$ for $D_N=(-1)^N\det M$, solved by Chebyshev polynomials of the second kind: $D_N=b^N\sinh((N+1)\eta)/\sinh\eta$. The asymptotic statements follow from $\sinh((N+1)\eta)\sim\tfrac12e^{(N+1)\eta}$ and from $\eta=\ln(\Delta/b)+O(b^2/\Delta^2)$. Prerequisites include the cofactor formula for inverse matrix entries, the Chebyshev closed form of tridiagonal Toeplitz determinants, and the definition of the Löwdin effective Hamiltonian by Schur complement.

## Sources

- [H. M. McConnell, Intramolecular charge transfer in aromatic free radicals, J. Chem. Phys. 35 (1961) 508–515](https://doi.org/10.1063/1.1731961)
