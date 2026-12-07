# Peeling the elements of rank zero, all numbers of ranks together

Let $s$ be a nonempty
finite subset of a partially ordered set. The number of strictly monotone surjections of $s$ onto
$\{0, 1, \dots, z-1\}$, summed over all $z \le |s|$, equals the sum, over the nonempty sets $E$
of minimal elements of $s$, of the same number for $s \setminus E$, summed over all
$z \le |s \setminus E|$ (there are none onto more ranks than elements, by
`FinPoset.card_strictSurjections_eq_zero`).
