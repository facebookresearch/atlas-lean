# Occurrences are equal windows

For lists $p$ and $t$ over a type with decidable equality
and every natural number $s$, the offset $s$ is an occurrence of $p$ in $t$ if and only if
$s + |p| \le |t|$ and the window $t[s, s + |p|)$, made of the $|p|$ entries of $t$ that follow
its first $s$ entries, equals $p$. For a nonempty pattern this is the condition
$0 \le s \le |t| - |p|$ and $t[s, s + |p|) = p$ read in the integers; the empty pattern occurs
at every $s \le |t|$.
