# Van Vleck Second-Moment Formula

For a rigid lattice of like spins with secular dipolar coupling, the second moment of the resonance line is an exact lattice sum obtained by the trace method, independent of any lineshape assumption; its powder average carries the factor $3/5$, and all odd moments vanish.

Let $N\ge2$ like spins $I\ge\tfrac12$ with gyromagnetic ratio $\gamma$ occupy fixed positions, with $r_{jk}>0$ the distances and $\theta_{jk}$ the angles of the vectors $r_{jk}$ to the static field. In the rotating frame let

$$
H_D=\sum_{j<k}b_{jk}\,\frac{1-3\cos^2\theta_{jk}}{2}\left(3I_{jz}I_{kz}-I_j\cdot I_k\right),\qquad b_{jk}=\frac{\mu_0}{4\pi}\frac{\gamma^2\hbar}{r_{jk}^3},
$$

and define, in the high-temperature limit, the line moments $M_n=\int\Delta^nf(\Delta)\,d\Delta$ of the normalized absorption $f$, whose Fourier transform is $G(t)=\operatorname{tr}(e^{iH_Dt}I_xe^{-iH_Dt}I_x)/\operatorname{tr}(I_x^2)$, $I_x=\sum_jI_{jx}$. Then $M_n$ exists for all $n$, $M_n=0$ for every odd $n$, and

$$
M_2=-\frac{\operatorname{tr}([H_D,I_x]^2)}{\operatorname{tr}(I_x^2)}=\frac34\Big(\frac{\mu_0}{4\pi}\Big)^2\gamma^4\hbar^2I(I+1)\frac1N\sum_{j\neq k}\frac{(1-3\cos^2\theta_{jk})^2}{r_{jk}^6}.
$$

If the orientation of the sample is averaged isotropically (each $\cos\theta_{jk}$ uniform on $[-1,1]$ with fixed $r_{jk}$), then

$$
\langle M_2\rangle=\frac35\Big(\frac{\mu_0}{4\pi}\Big)^2\gamma^4\hbar^2I(I+1)\frac1N\sum_{j\neq k}\frac1{r_{jk}^6}.
$$

## Context

Van Vleck's moment method gives exact, model-free information about dipolar linewidths in solids and remains a standard way to test structural models against wide-line and solid-state NMR data.

## Depends on

None.

## Proof depends on

None.

## Expansion

Moments are derivatives of $G$ at $t=0$, so $M_2=-G''(0)$ equals the stated trace ratio. Expanding the commutator, only terms with the same pair survive the trace, and the single-spin traces $\operatorname{tr}(I_\alpha^2)=\tfrac13I(I+1)(2I+1)$ evaluate the sum. Odd moments vanish because $H_D$ and $I_x$ are real matrices in the Zeeman product basis, which makes $G$ real and even. The powder factor uses $\langle(1-3u^2)^2\rangle=\tfrac45$ for $u$ uniform on $[-1,1]$, and $\tfrac34\cdot\tfrac45=\tfrac35$. Prerequisites are trace identities for spin operators on tensor products and the correspondence between moments and Taylor coefficients of the free-induction decay of a finite system.

## Sources

- J. H. Van Vleck, The Dipolar Broadening of Magnetic Resonance Lines in Crystals, Phys. Rev. 74, 1168-1183 (1948), [doi:10.1103/PhysRev.74.1168](https://doi.org/10.1103/PhysRev.74.1168)
