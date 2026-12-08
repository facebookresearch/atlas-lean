# Traveling Tournament Three Feasible

An instance (`TravelingTournamentInstance`, as for the UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM) is a pair $(D, K)$: the distance matrix $D$, given row by row with one row per team ($D_{ab}$ is entry $b$ of row $a$, and an entry beyond the end of a row reads as $0$), and the bound $K$. Some double round robin schedule with at most 3 consecutive home or away matches and no
repeaters has total travel distance at most `K`.
