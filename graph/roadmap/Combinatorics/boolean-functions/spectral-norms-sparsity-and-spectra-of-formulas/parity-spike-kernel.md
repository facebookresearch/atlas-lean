# A minimum-energy parity interpolant at one input

Fix a point $a$ of the uniform $n$-bit sign cube and a nonempty finite family $F$ of
frequencies. Average the parities in $F$ after signing each so it equals one at $a$.
The resulting kernel $K_a$ satisfies $K_a(a)=1$. Away from $a$ its total squared value
is $2^n/|F|-1$. More precisely, for any real $g$ supported in Fourier space on $F$ with
$g(a)=1$, its mean square is $1/|F|+\mathbb E[(g-K_a)^2]$. Thus the kernel is the unique
minimum-energy interpolant, without any condition on the levels represented in $F$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 5.15(a–c), pp. 135–136, defines the signed parity kernel and asks for its normalization and energy in a probabilistic approximation argument. Parseval is in §1.3, pp. 24–25. The minimum-energy characterization and its equality conditions are proved here.
