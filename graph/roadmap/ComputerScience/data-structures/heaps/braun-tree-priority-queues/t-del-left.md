# T Del Left

Step count of deleting the leftmost element: 0 on `Leaf`, 1 on
   a node with a `Leaf` left child, otherwise 2 plus the step count
   of deleting from the left child (charged whether or not `delLeft`
   succeeds).
