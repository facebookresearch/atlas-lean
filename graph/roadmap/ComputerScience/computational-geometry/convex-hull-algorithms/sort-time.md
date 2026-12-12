# Cost of sorting

The running-time model charges `n * Nat.clog 2 n` units, that is
$n \lceil \log_2 n \rceil$, to sort `n` points by $x$-coordinate. This is the model's sorting
charge, not an exact comparison count.
