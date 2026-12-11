# List fast rec eq

The one-step unfolding equation for `list_fast_rec`:
   `list_fast_rec ts = []` when no tree in `ts` is non-`Leaf`;
   otherwise it is the roots of the non-`Leaf` trees followed by
   `list_fast_rec` of their children.
