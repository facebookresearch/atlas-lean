# Blockers

The **blockers** of request `S` for bidder `i`: the winners of the greedy run after erasing
one occurrence of `i` from `order` (`order.erase i`) whose requests meet `S`, in scan order.
When `order` is duplicate-free (`order.Nodup`), this is the greedy run without `i`.
