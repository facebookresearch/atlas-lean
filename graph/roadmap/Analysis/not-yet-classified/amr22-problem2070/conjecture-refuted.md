# Conjecture refuted

Resolved false: Bank-Laine conjecture as formalized (every transcendental entire H of finite
non-integer order and every independent solution pair have lambda(f1 f2)=infinity) is refuted.
Bergweiler-Eremenko (JEMS 2017) give A of order 1+log^2(p/q)/(4 pi^2) (p,q odd; non-integer,
e.g. p=3,q=1 gives ~1.03) with solutions w1, w2 where lambda(w1)=rho(A) and w2 is zero-free, so
lambda(E)=rho(A)< infinity; their 2019 paper extends to every order >1/2. Checked the Lean
encoding: maxModulus/order limsup, exponent of convergence as inf of alpha>0 with summable
|z|^-alpha over zeros (zeros of E are simple, finite exponent gives a non-top value), polynomial
exclusion, order != top and != every natural number. The counterexample satisfies every
hypothesis, so the target is false. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: W. Bergweiler, A. Eremenko, On the
Bank-Laine conjecture, J. Eur. Math. Soc. 19 (2017) 1899-1909, https://arxiv.org/abs/1408.2400;
W. Bergweiler, A. Eremenko, Quasiconformal surgery and linear differential equations, J. Anal.
Math. 137 (2019), https://arxiv.org/abs/1510.05731; Hayman-Lingham, Research Problems in
Function Theory, Problem 2.70 and Update 2.70, https://arxiv.org/html/1809.07200. Moved from
`OpenConjectures/Analysis/AMR22Problem2070`.
