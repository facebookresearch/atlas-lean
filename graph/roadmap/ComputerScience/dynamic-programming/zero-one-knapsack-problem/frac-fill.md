# Fractional fill along an order

For an order $o$ of positions and a remaining capacity
$c$, the fill takes the head $i$ of $o$ whole and continues with capacity $c - w_i$ if
$w_i \le c$; otherwise it takes the fraction $c / w_i$ of $i$ and stops. The result is the
vector of fractions, zero on every position the fill does not reach.
