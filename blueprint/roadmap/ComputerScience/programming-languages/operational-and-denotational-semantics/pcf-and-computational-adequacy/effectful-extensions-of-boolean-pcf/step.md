# Call-by-value reduction of Boolean PCF

$M \longrightarrow N$ holds when
$M = E[M']$ and $N = E[N']$ for an evaluation context $E$ and a head reduction $M' \to N'$, or
when $M = E[\mathbf{fail}]$ and $N = \mathbf{fail}$.
