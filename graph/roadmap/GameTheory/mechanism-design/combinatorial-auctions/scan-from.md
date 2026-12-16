# Greedy scan

Starting from the set `used` of allocated goods, process the bidders of
the list in order: accept a bidder whose request is disjoint from `used`, adding its request
to `used`, and reject the others. The result lists the accepted bidders in scan order.
