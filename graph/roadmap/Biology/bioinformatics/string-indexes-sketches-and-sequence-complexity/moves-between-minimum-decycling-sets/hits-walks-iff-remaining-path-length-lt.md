# The remaining path length is the exact window

For a decycling set `M` of words
`Fin k → Fin σ` (`IsDecyclingSet M`) and a number `l`, every walk of `l` vertices of the de Bruijn
graph meets `M` (`HitsWalks M l`) if and only if `remainingPathLength M < l`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the remaining path length is the window guarantee of the scheme that selects the $k$-mers of `M`).
