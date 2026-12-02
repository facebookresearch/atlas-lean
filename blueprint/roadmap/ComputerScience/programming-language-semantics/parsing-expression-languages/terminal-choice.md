# Ordered terminal choice

Turn a list of terminals into a right-associated prioritized
choice of their terminal expressions, in list order. A singleton is just its terminal; the
empty list is `!ε` (always fails). For `.`, use any listing of all terminals without repetitions;
the order can affect step counts. Source: Bryan Ford, POPL 2004, §3.2, which desugars `.` and
character classes into ordered choices of the listed terminals. Ford does not specify the nullary
case; encoding the empty list as `!ε` is a local convention.
