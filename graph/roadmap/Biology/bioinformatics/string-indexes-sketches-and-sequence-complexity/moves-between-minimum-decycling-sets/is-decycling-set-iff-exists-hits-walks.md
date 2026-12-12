# Window guarantee if and only if decycling

A set `M` of words `Fin k → Fin σ` is decycling
(`IsDecyclingSet M`) if and only if there is a number `l` such that every walk of `l` vertices of
the de Bruijn graph meets `M` (`HitsWalks M l`), that is, selecting the words of `M` gives a
window guarantee.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 1 (a sketching method with a window guarantee selects $k$-mers from a decycling set, and the indicator function of a decycling set defines a context-free sketching method with a window guarantee).
