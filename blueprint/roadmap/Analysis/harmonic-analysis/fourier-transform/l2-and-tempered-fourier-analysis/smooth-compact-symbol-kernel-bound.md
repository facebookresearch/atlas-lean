# Smooth compact Fourier symbols have L1 kernels

Let L be an integer with L>n/2. A smooth compactly supported symbol m has k=F_inverse m in L1, with||k||1≤C_(n,L) sum_(|alpha|≤L)||D^alpha m||2. Therefore symbols supported in one fixed compact set with uniformly bounded derivatives through orderL have uniformly bounded L1 kernels.

## Proof sketch

Apply Cauchy–Schwarz with weight(1+||x||²)^(−L/2). The squared decaying weight(1+||x||²)^(-L) is integrable because L>n/2. Expand the polynomial(1+||x||²)^L and apply the native Plancherel identity and the Fourier derivative formula to each x^alpha k term, inserting the fixed2pi constants. This bounds the weighted L2 norm by the displayed finite derivative sum. Compact support then converts uniform derivative suprema to the L2 bounds.

## Depends on

- [The unitary L2 Fourier transform on Euclidean space](l2-fourier-transform.md)

## Proof depends on

- [Plancherel norm and inner-product identities](l2-plancherel-identity.md)
- [Fourier transform exchanges Schwartz differentiation and multiplication](schwartz-fourier-derivative.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Lemma6.1.5 and its Cauchy–Schwarz/Parseval proof, printed p.135.
