# Issue a Wiesner banknote

Given a ledger (a partial map from serial numbers to pairs of
$n$-bit strings) and an unused serial number `id`, sample $x$ and $\theta$ independently and
uniformly. Record $(x,\theta)$ at `id` and issue its BB84 product state under that serial number.
Returns the finite random variable of updated ledgers and quantum states, with the chosen `id`
fixed. For $n=0$ the sole key is the pair of empty strings. See Molina, Vidick, and Watrous,
§§3, 3.2 and 3.4.
