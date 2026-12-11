# PRF advantage with the distinguisher coins sampled first

For a keyed function
$F : K \to X \to Y$ and a Boolean-output adaptive oracle experiment $D$ with coins in $S$, let
$K$, $X$, $Y$ and $S$ be finite with $K$, $Y$ and $S$ nonempty. Its PRF advantage equals the
advantage between the games that first sample uniform $s$ and then run $D(s)$ against $F_k$
for an independent uniform key $k$ or against an independent uniform function $X \to Y$,
respectively.
