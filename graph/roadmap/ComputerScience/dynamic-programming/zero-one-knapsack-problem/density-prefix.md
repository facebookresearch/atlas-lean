# Prefix along an order

For an order $o$ of positions and a capacity $c$, the prefix takes
the head $i$ of $o$ and continues with capacity $c - w_i$ if $w_i \le c$, and otherwise stops.
