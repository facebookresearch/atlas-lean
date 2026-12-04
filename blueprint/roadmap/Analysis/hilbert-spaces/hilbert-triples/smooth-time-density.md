# Smooth approximation in the Hilbert-triple energy space

For a real Gelfand triple and T>0, if u∈L2(0,T;V) has distributional V*-derivative u′∈L2(0,T;V*), there are u_n∈C1([0,T];V) with u_n→u in L2(V) and u_n′→u′ in L2(V*).

## Proof sketch

First replace t by delta+(1−2delta/T)t, keeping the whole closed interval inside the original open interval. Bochner L2 continuity under these affine time changes gives convergence of both u and its derivative. On a small enlarged interval the rescaled function is defined without endpoint traces, so convolve in time with a smooth compactly supported approximate identity. Its V-valued convolution is C1; its derivative is the same convolution of the V*-derivative. The L2 approximation proof extends from scalar functions by finite simple-function approximation and the norm inequality for Bochner integrals. Choose a diagonal delta/regularization sequence.

## Depends on

- [A real Gelfand Hilbert triple](gelfand-hilbert-triple.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem4.22 and its norm-approximation proof, printed p.109; Hilbert-triple framework before Theorem10.9.
