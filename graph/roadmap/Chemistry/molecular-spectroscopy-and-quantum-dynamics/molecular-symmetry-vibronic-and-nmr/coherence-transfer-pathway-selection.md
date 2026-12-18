# Coherence-Transfer Pathway Selection by Phase Cycling

Shifting the radiofrequency phase of a pulse by $\phi$ multiplies each density-operator component that changes coherence order by $\Delta p$ by $e^{-i\Delta p\,\phi}$; cycling the phase through $N$ equally spaced values with matched receiver phase retains exactly the pathways with $\Delta p\equiv\Delta p_0\pmod N$.

Let $F_z$ be the total $z$-angular momentum on a finite-dimensional spin space with integer or half-integer eigenvalues, and decompose operators as $X=\sum_{p\in\mathbb Z}X^{(p)}$ with $[F_z,X^{(p)}]=pX^{(p)}$ (coherence order $p$). For a pulse propagator $U_0$ and phase $\phi\in\mathbb R$, define $U_\phi=e^{-i\phi F_z}U_0e^{i\phi F_z}$. Then for all $p,p'$,

$$
\big[U_\phi X^{(p)}U_\phi^\dagger\big]^{(p')}=e^{-i(p'-p)\phi}\,\big[U_0X^{(p)}U_0^\dagger\big]^{(p')} .
$$

Consider an experiment in which the density operator evolves through propagators that commute with $F_z$ (secular free evolution in the rotating frame) and through pulses, one of which is replaced by $U_{\phi_k}$ with $\phi_k=2\pi k/N$, $k=0,\dots,N-1$, $N\ge1$, all other propagators fixed, and the complex signal is a fixed linear functional of the final density operator. Let $s_k$ be the signal of the $k$-th transient and form

$$
\bar s=\frac1N\sum_{k=0}^{N-1}e^{i\Delta p_0\phi_k}\,s_k
$$

(receiver phase $-\Delta p_0\phi_k$). Writing $s_0=\sum_{\Delta p}s_{\Delta p}$ as the sum of contributions of pathways whose order changes by $\Delta p$ at the cycled pulse, one has $\bar s=\sum_{\Delta p\equiv\Delta p_0\ (\mathrm{mod}\ N)}s_{\Delta p}$.

## Context

This discrete-Fourier selection rule underlies phase cycling in two-dimensional and multiple-quantum NMR, allowing a chosen coherence-transfer pathway to be isolated from all others.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $e^{i\phi F_z}X^{(p)}e^{-i\phi F_z}=e^{ip\phi}X^{(p)}$, conjugating by $U_\phi$ gives $e^{ip\phi}e^{-i\phi F_z}(U_0X^{(p)}U_0^\dagger)e^{i\phi F_z}$, and the order-$p'$ part acquires $e^{-ip'\phi}$. Propagators commuting with $F_z$ preserve every order, so each pathway's contribution to $s_k$ is $e^{-i\Delta p\phi_k}s_{\Delta p}$, with pathways resolved by order before and after the cycled pulse. The average is then $\sum_{\Delta p}s_{\Delta p}\frac1N\sum_ke^{-2\pi ik(\Delta p-\Delta p_0)/N}$, and the inner sum is the indicator of $N\mid(\Delta p-\Delta p_0)$. Prerequisites are the grading of operator space by the adjoint action of $F_z$ and orthogonality of the characters of $\mathbb Z/N\mathbb Z$.

## Sources

- G. Bodenhausen, H. Kogler, R. R. Ernst, Selection of coherence-transfer pathways in NMR pulse experiments, J. Magn. Reson. 58, 370-388 (1984), [doi:10.1016/0022-2364(84)90142-2](https://doi.org/10.1016/0022-2364%2884%2990142-2)
