# Leftward tangent walk

Starting from index `i` into `Hl` and index `j` into `Hr`,
retreat `i` while $\mathrm{Orient}(p'', p', q') \le 0$ for the predecessor $q'$ of
$p' = Hl[i]$, where $p'' = Hr[j]$. Returns the final indices and the number of orientation
tests performed. The fuel argument bounds the number of steps.
