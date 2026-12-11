# Rightward tangent walk

Starting from index `i` into `Hl` and index `j` into `Hr`,
advance `j` while $\mathrm{Orient}(p', p'', q'') \ge 0$ for the successor $q''$ of
$p'' = Hr[j]$, where $p' = Hl[i]$. Returns the final indices and the number of orientation
tests performed. The fuel argument bounds the number of steps.
