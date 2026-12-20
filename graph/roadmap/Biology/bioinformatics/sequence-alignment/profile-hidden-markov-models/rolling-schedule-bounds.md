# Rolling Schedule bounds

Let $L, d, T, E \in \mathbb{N}$ and $c > 0$, let $\mathrm{pred}$ be predecessor sets on
`Fin M` in which every state lies in at most $D$ of the sets (outgoing degree at most $D$), write
$[n] = \{0, \dots, n - 1\}$, and let $b = \lceil (T + E)/c \rceil$, computed as
$\lfloor (T + E + c - 1)/c \rfloor$. Then:

* $b \le r$ if and only if $T + E \le r c$, for every $r$, so $b$ is the least number of batches
  of $c$ parameters that covers $T + E$ parameters;
* the index type $\{0, 1\}^2 \times [L]^d \times [M] \times [c]$ (two double-column buffers) has
  $4 L^d M c$ elements;
* the index type $[\lfloor \log_2 L \rfloor + 1] \times [L]^d \times [M]$ (one state column per
  binary checkpoint level, with $\lfloor \log_2 0 \rfloor$ read as $0$) has
  $(\lfloor \log_2 L \rfloor + 1)\, L^d M$ elements;
* the index type of visits, by batch in $[b]$, site of the $(d+1)$-dimensional grid $[L]^{d+1}$
  and `SiteVisit`, has at most $b\, L^{d+1} M (1 + 2D)$ elements.

The theorem counts these index types only: it does not prove that a multidimensional HMM sweep
realizes this traversal, and the algorithmic complexity corollary remains open here. The counts
are derived here; I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231 (Methods and
results, after Theorem 2, and Discussion) give only asymptotic memory and time requirements, in
another form, which this theorem does not prove.
