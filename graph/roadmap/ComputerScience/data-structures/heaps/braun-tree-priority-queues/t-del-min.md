# T Del Min

Step count of deleting the minimum: 0 on `Leaf` and on a node
   with a `Leaf` left child; otherwise the `tDelLeft` cost plus the
   `tSiftDown` cost when `delLeft` succeeds (the `tDelLeft` cost
   alone when it returns `none`).
