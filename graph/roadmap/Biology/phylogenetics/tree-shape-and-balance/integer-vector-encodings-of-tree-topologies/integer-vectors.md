# Integer Vectors

Phylo2Vec vectors on `n` leaves: integer vectors $v : \mathrm{Fin}(n - 1) \to \mathbb{Z}$ with
$0 \le v(k) \le 2k$ for every `k`. Coordinate `k` is the source's coordinate $j = k + 1$, whose
range is $\{0, \dots, 2(j - 1)\}$.
