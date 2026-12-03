# Pairing of truncated mod-p Adams towers

For the canonical HF_p tower, put I=fib(S→HF_p) and K_{s,r}=cofib(I^{∧(s+r)}→I^{∧s}).
There are compatible pairings K_{s,r}∧K_{t,r}→K_{s+t,r} for r≥1, compatible with the
truncated-tower boundary maps and their Leibniz sign.

## Proof sketch

Replace the tower maps by inclusions. The smash quotient is I^s∧I^t modulo the union
I^{s+r}∧I^t∪I^s∧I^{t+r}; both pieces map into I^{s+t+r}. The quotient therefore maps to
K_{s+t,r}. The diagram of these quotients at r and 2r identifies the boundary as the sum
of the two boundaries, with the suspension interchange sign.

## Depends on

- [The canonical spectrum Adams resolution](adams-resolution.md)
- [The smash product of spectra](../../smash-product-of-spectra.md)

## Sources

- Douglas Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, second edition, AMS Chelsea, 2004 — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Lemma 2.3.6(d)–(e) and complete quotient/diagram proof, pp55–56.
