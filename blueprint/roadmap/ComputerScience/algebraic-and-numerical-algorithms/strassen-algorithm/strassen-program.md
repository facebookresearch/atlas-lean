# Strassen's straight-line program

Over $R$, with inputs the entries $x_{ik}$ and
$y_{kj}$ of two $2 \times 2$ matrices and outputs the entries $z_{ij}$ of a $2 \times 2$ matrix,
the program computes, in this order,
$p_1 = (x_{11} + x_{22})(y_{11} + y_{22})$, $p_2 = (x_{21} + x_{22}) y_{11}$,
$p_3 = x_{11}(y_{12} - y_{22})$, $p_4 = x_{22}(y_{21} - y_{11})$,
$p_5 = (x_{11} + x_{12}) y_{22}$, $p_6 = (x_{21} - x_{11})(y_{11} + y_{12})$,
$p_7 = (x_{12} - x_{22})(y_{21} + y_{22})$, then
$z_{11} = ((p_1 + p_4) - p_5) + p_7$, $z_{12} = p_3 + p_5$, $z_{21} = p_2 + p_4$ and
$z_{22} = ((p_1 + p_3) - p_2) + p_6$: ten additions or subtractions, seven multiplications and
eight more additions or subtractions, one step each. Indices $1, 2$ are positions $0, 1$.
