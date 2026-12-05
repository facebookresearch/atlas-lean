# Median-of-medians selection with structural events

Given a list $L$ over a linear order
and a zero-based rank $k$, this computation charges $|L| + 2$ events for computing $|L|$ and
testing $k < |L|$. If $k \ge |L|$ it returns nothing. Otherwise it charges $|L| + 1$ events for
computing $|L|$ again as the budget of nested calls and runs the following recursion on
$(L, k)$. A call without budget costs $1$ event and returns nothing. A call on a list $Y$ with
rank $r$ charges $|Y| + 3$ events for the call, for computing $|Y|$ and for testing
$|Y| \le 140$. If $|Y| \le 140$ it runs quickselect with structural events on $Y$ at rank $r$.
Otherwise it computes the group medians $M$ of $Y$ with structural events, charges $|M| + 2$
events for computing $\lfloor |M|/2 \rfloor$, recursively selects the entry of $M$ at that rank
and charges $1$ event for inspecting the result, returning nothing if there is none. Given a
pivot $x$, it forms the three-way partition of $Y$ around $x$ with structural events, with
blocks $B$, $E$ and $A$, and charges $|B| + 2$ events for computing $|B|$ and testing $r < |B|$.
If $r < |B|$ it recurses on $B$ with rank $r$. Otherwise it charges $|B| + |E| + 4$ events for
computing $|B| + |E|$ and testing $r < |B| + |E|$; if that holds it charges $1$ more event and
returns $x$, and otherwise it charges $|B| + |E| + 4$ more events for computing
$r - (|B| + |E|)$ and recurses on $A$ with that rank.
