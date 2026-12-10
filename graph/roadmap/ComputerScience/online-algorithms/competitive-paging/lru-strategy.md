# LRU as a strategy

For a capacity $k$ and an initial cache $c_0$, the strategy that answers
a request $p$ that follows the requests $\sigma$ with the event of one LRU step with capacity $k$
serving $p$ from the cache that LRU holds after serving $\sigma$ from $c_0$. On the empty history,
which no run asks about, it answers with a hit on the default page.
