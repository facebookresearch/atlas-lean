# Paging as an online problem

For a capacity $k$ and a legal cache $c_0$ (a list of
distinct pages, at most $k$ of them), the online problem whose requests are pages and whose
answers are cache events: every request sequence is legal; a trace of requests and answers is
feasible when its events lead from $c_0$ to some cache by legal cache transitions with capacity
$k$ and each event serves the page requested with it; the cost of a trace is its number of
misses.
