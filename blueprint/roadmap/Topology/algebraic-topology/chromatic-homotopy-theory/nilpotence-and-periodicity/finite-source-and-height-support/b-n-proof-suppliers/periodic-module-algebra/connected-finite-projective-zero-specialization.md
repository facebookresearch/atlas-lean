# A nonzero scalar target detects zero finite projectives over a connected ring

Let A be commutative with connected Spec(A), let $A\to C$ be a unital map with C nonzero, and let M be finitely generated projective over A. If $M\otimes_A C=0$, then M=0.

## Proof sketch

Choose a prime $\mathfrak p$ of the commutative ring A containing the proper ideal $\ker(A\to C)$; it is proper because the map is unital and C is nonzero. Regard C as an A-module, without assuming C commutative. Its element $1_C/1$ remains nonzero after localization at $\mathfrak p$: an annihilator $s\notin\mathfrak p$ would satisfy $f(s)1_C=0$, putting s in the kernel. By constant rank, $M_{\mathfrak p}$ is free of rank r. Localizing the zero tensor gives $(C_{\mathfrak p})^r=0$, hence r=0. All prime localizations of M then vanish and M=0. For the actual commutative B(n) quotient S one may also use $S\to\mathbb F_p$ with $v_n\mapsto1$. No faithfulness on arbitrary A-modules or ordinary-field status of S is asserted.

## Depends on

## Proof depends on

- [Finite projective rank is locally constant without Noetherianness](finite-projective-rank-locally-constant.md)

## Sources

- C.A.Weibel, The K-book, GSM 145, AMS 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), I Corollary 2.2.2 and connected-rank discussion; nonzero-target zero reflection is the explicit residue-field argument.
