# T del Min

Step-counting version of `delMin`: 0 on `Leaf` and on a node with
   a `Leaf` left child; otherwise `T_delLeft` of the left child plus
   `T_siftDown` of the sift-down step (or 0 when `delLeft` returns
   `none`).
