# Ons Gram eq elliptical Gram

The Gram component equals the elliptical Gram matrix:
`onsGram K g γ ε x0 t = ellipticalGram (ε • 1) (fun s => g s (onsIter …)) t` with
`fun s => WithLp.ofLp (g s (onsIter K g γ ε x0 s))`, and no hypotheses. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9.
