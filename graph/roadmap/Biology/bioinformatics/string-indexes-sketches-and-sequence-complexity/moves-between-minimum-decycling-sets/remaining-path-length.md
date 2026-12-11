# Remaining path length

For a set `M` of words `Fin k → Fin σ`, the remaining path length is
the supremum in `ℕ` of the numbers `l` such that some walk of `l` vertices of the de Bruijn graph
avoids `M`, that is `¬ HitsWalks M l`. When these numbers are unbounded, as for a set that is not
decycling, `sSup` on `ℕ` gives `0`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the length of the longest path of the DAG left after removing `M`, counted in vertices as in the proof of Proposition 7).
